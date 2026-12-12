module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch5x33
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 5) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 8724817984)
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
include s h in
private theorem c9 : Cut (present s) 0 671012166506809493682568869779570326757088812716500064345328173422726895592593265839298186408386942730830848 := bareCut s h 1 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^37) 0 := oneCut s h eq 37 5132 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^43) 0 := oneCut s h eq 43 5260 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^55) 0 := oneCut s h eq 55 5138 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^67) 0 := oneCut s h eq 67 5266 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^79) 0 := oneCut s h eq 79 5266 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^85) 0 := oneCut s h eq 85 5260 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^109) 0 := oneCut s h eq 109 5156 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^133) 0 := oneCut s h eq 133 5132 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^136) 0 := oneCut s h eq 136 5164 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^139) 0 := oneCut s h eq 139 4142 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^142) 0 := oneCut s h eq 142 4142 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^145) 0 := oneCut s h eq 145 5168 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^151) 0 := oneCut s h eq 151 5138 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^154) 0 := oneCut s h eq 154 5170 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^157) 0 := oneCut s h eq 157 5156 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^160) 0 := oneCut s h eq 160 5172 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^163) 0 := oneCut s h eq 163 4150 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^166) 0 := oneCut s h eq 166 4150 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^169) 0 := oneCut s h eq 169 5680 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^175) 0 := oneCut s h eq 175 4154 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^178) 0 := oneCut s h eq 178 4154 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^181) 0 := oneCut s h eq 181 4156 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^184) 0 := oneCut s h eq 184 4156 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^196) 0 := oneCut s h eq 196 8254 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^202) 0 := oneCut s h eq 202 5123 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^208) 0 := oneCut s h eq 208 5185 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^214) 0 := oneCut s h eq 214 5185 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^220) 0 := oneCut s h eq 220 5129 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^223) 0 := oneCut s h eq 223 5194 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^226) 0 := oneCut s h eq 226 4171 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^229) 0 := oneCut s h eq 229 5132 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^232) 0 := oneCut s h eq 232 5129 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^235) 0 := oneCut s h eq 235 4174 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^238) 0 := oneCut s h eq 238 4171 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^244) 0 := oneCut s h eq 244 5185 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^247) 0 := oneCut s h eq 247 5138 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^250) 0 := oneCut s h eq 250 5123 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^259) 0 := oneCut s h eq 259 5202 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^262) 0 := oneCut s h eq 262 5187 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^268) 0 := oneCut s h eq 268 5185 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^271) 0 := oneCut s h eq 271 4186 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^274) 0 := oneCut s h eq 274 4171 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^277) 0 := oneCut s h eq 277 5196 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^280) 0 := oneCut s h eq 280 5193 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^292) 0 := oneCut s h eq 292 5185 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^298) 0 := oneCut s h eq 298 5185 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^310) 0 := oneCut s h eq 310 5187 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^316) 0 := oneCut s h eq 316 5185 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^319) 0 := oneCut s h eq 319 5194 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^322) 0 := oneCut s h eq 322 4171 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^325) 0 := oneCut s h eq 325 4204 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^328) 0 := oneCut s h eq 328 4204 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^331) 0 := oneCut s h eq 331 4142 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^334) 0 := oneCut s h eq 334 4142 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^337) 0 := oneCut s h eq 337 5680 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^343) 0 := oneCut s h eq 343 4210 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^346) 0 := oneCut s h eq 346 4210 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^349) 0 := oneCut s h eq 349 5172 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^352) 0 := oneCut s h eq 352 5172 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^355) 0 := oneCut s h eq 355 4150 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^358) 0 := oneCut s h eq 358 4150 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^423) 0 := oneCut s h eq 423 5132 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^441) 0 := oneCut s h eq 441 5138 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^496) 0 := oneCut s h eq 496 5284 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^497) 0 := oneCut s h eq 497 5284 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^498) 0 := oneCut s h eq 498 5158 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^501) 0 := oneCut s h eq 501 5286 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^510) 0 := oneCut s h eq 510 9406 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^516) 0 := oneCut s h eq 516 4268 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^519) 0 := oneCut s h eq 519 4268 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^532) 0 := oneCut s h eq 532 5296 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^533) 0 := oneCut s h eq 533 5296 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^534) 0 := oneCut s h eq 534 4274 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^537) 0 := oneCut s h eq 537 4274 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^540) 0 := oneCut s h eq 540 4276 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^543) 0 := oneCut s h eq 543 4276 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^552) 0 := oneCut s h eq 552 5172 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^555) 0 := oneCut s h eq 555 5304 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^585) 0 := oneCut s h eq 585 5123 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^586) 0 := oneCut s h eq 586 5123 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^587) 0 := oneCut s h eq 587 5123 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^594) 0 := oneCut s h eq 594 5254 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^597) 0 := oneCut s h eq 597 5187 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^603) 0 := oneCut s h eq 603 5129 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^604) 0 := oneCut s h eq 604 5129 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^605) 0 := oneCut s h eq 605 5129 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^606) 0 := oneCut s h eq 606 5194 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^609) 0 := oneCut s h eq 609 4171 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^612) 0 := oneCut s h eq 612 1032 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^615) 0 := oneCut s h eq 615 1032 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^630) 0 := oneCut s h eq 630 1026 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^633) 0 := oneCut s h eq 633 1026 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^648) 0 := oneCut s h eq 648 5272 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^651) 0 := oneCut s h eq 651 5193 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^679) 0 := oneCut s h eq 679 5266 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^680) 0 := oneCut s h eq 680 5266 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^681) 0 := oneCut s h eq 681 5187 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^682) 0 := oneCut s h eq 682 5187 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^683) 0 := oneCut s h eq 683 5187 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^684) 0 := oneCut s h eq 684 5164 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^685) 0 := oneCut s h eq 685 5164 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^686) 0 := oneCut s h eq 686 5164 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^697) 0 := oneCut s h eq 697 5260 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^698) 0 := oneCut s h eq 698 5260 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^699) 0 := oneCut s h eq 699 5193 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^700) 0 := oneCut s h eq 700 5193 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^701) 0 := oneCut s h eq 701 5193 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^702) 0 := oneCut s h eq 702 5194 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^705) 0 := oneCut s h eq 705 4171 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^708) 0 := oneCut s h eq 708 4204 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^711) 0 := oneCut s h eq 711 4204 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^720) 0 := oneCut s h eq 720 5170 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^721) 0 := oneCut s h eq 721 5170 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^722) 0 := oneCut s h eq 722 5170 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^726) 0 := oneCut s h eq 726 4210 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^729) 0 := oneCut s h eq 729 4210 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^732) 0 := oneCut s h eq 732 4276 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^735) 0 := oneCut s h eq 735 4276 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^807) 0 := oneCut s h eq 807 5388 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^809) 0 := oneCut s h eq 809 5388 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^811) 0 := oneCut s h eq 811 5134 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^814) 0 := oneCut s h eq 814 5390 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^825) 0 := oneCut s h eq 825 5394 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^827) 0 := oneCut s h eq 827 5394 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^835) 0 := oneCut s h eq 835 5142 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^838) 0 := oneCut s h eq 838 5398 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^846) 0 := oneCut s h eq 846 5394 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^847) 0 := oneCut s h eq 847 5266 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^848) 0 := oneCut s h eq 848 5266 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^852) 0 := oneCut s h eq 852 5164 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^853) 0 := oneCut s h eq 853 5164 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^854) 0 := oneCut s h eq 854 5164 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^880) 0 := oneCut s h eq 880 5156 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^901) 0 := oneCut s h eq 901 4396 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^904) 0 := oneCut s h eq 904 4396 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^915) 0 := oneCut s h eq 915 5424 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^917) 0 := oneCut s h eq 917 5424 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^919) 0 := oneCut s h eq 919 4402 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^922) 0 := oneCut s h eq 922 4402 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^925) 0 := oneCut s h eq 925 4404 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^928) 0 := oneCut s h eq 928 4404 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^936) 0 := oneCut s h eq 936 5172 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^937) 0 := oneCut s h eq 937 5172 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^938) 0 := oneCut s h eq 938 5172 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^943) 0 := oneCut s h eq 943 4154 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^946) 0 := oneCut s h eq 946 4154 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^949) 0 := oneCut s h eq 949 4156 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^952) 0 := oneCut s h eq 952 4156 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^970) 0 := oneCut s h eq 970 5123 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^976) 0 := oneCut s h eq 976 5185 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^987) 0 := oneCut s h eq 987 1088 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^988) 0 := oneCut s h eq 988 1088 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^989) 0 := oneCut s h eq 989 1088 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^991) 0 := oneCut s h eq 991 1088 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^994) 0 := oneCut s h eq 994 4171 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^997) 0 := oneCut s h eq 997 5132 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^1000) 0 := oneCut s h eq 1000 5133 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^1011) 0 := oneCut s h eq 1011 5185 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^1012) 0 := oneCut s h eq 1012 5185 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^1013) 0 := oneCut s h eq 1013 5185 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^1015) 0 := oneCut s h eq 1015 1026 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^1018) 0 := oneCut s h eq 1018 1026 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^1035) 0 := oneCut s h eq 1035 1088 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^1036) 0 := oneCut s h eq 1036 1088 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^1037) 0 := oneCut s h eq 1037 1088 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^1039) 0 := oneCut s h eq 1039 4186 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^1042) 0 := oneCut s h eq 1042 4171 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^1045) 0 := oneCut s h eq 1045 5164 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^1048) 0 := oneCut s h eq 1048 1088 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^1060) 0 := oneCut s h eq 1060 5185 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^1081) 0 := oneCut s h eq 1081 5480 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^1084) 0 := oneCut s h eq 1084 1088 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^1105) 0 := oneCut s h eq 1105 5170 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^1108) 0 := oneCut s h eq 1108 5488 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^1323) 0 := oneCut s h eq 1323 5172 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^1419) 0 := oneCut s h eq 1419 1088 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^1468) 0 := oneCut s h eq 1468 1088 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^1492) 0 := oneCut s h eq 1492 5170 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 5644 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 5644 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5644 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5260 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^1580) 0 := oneCut s h eq 1580 5260 (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 5650 (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 5650 (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 5170 (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 5170 (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) (2^1604) 0 := oneCut s h eq 1604 5170 (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^1616) 0 := oneCut s h eq 1616 5146 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^1619) 0 := oneCut s h eq 1619 5658 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^1622) 0 := oneCut s h eq 1622 5148 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^1625) 0 := oneCut s h eq 1625 5660 (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 5668 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 5668 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 5172 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^1651) 0 := oneCut s h eq 1651 5172 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^1652) 0 := oneCut s h eq 1652 5172 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^1670) 0 := oneCut s h eq 1670 4652 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^1673) 0 := oneCut s h eq 1673 4652 (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^1676) 0 := oneCut s h eq 1676 4142 (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^1679) 0 := oneCut s h eq 1679 4142 (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^1685) 0 := oneCut s h eq 1685 5168 (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^1688) 0 := oneCut s h eq 1688 4658 (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) (2^1691) 0 := oneCut s h eq 1691 4658 (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^1694) 0 := oneCut s h eq 1694 4660 (by decide +kernel)
include s h eq in
private theorem c215 : Cut (present s) (2^1697) 0 := oneCut s h eq 1697 4660 (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^1700) 0 := oneCut s h eq 1700 4150 (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^1703) 0 := oneCut s h eq 1703 4150 (by decide +kernel)
include s h eq in
private theorem c218 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 1088 (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 1088 (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^1739) 0 := oneCut s h eq 1739 1088 (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^1743) 0 := oneCut s h eq 1743 5185 (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^1744) 0 := oneCut s h eq 1744 5185 (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) (2^1745) 0 := oneCut s h eq 1745 5185 (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 1088 (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 1088 (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^1751) 0 := oneCut s h eq 1751 1088 (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^1757) 0 := oneCut s h eq 1757 5129 (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^1760) 0 := oneCut s h eq 1760 1088 (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^1763) 0 := oneCut s h eq 1763 4171 (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) (2^1766) 0 := oneCut s h eq 1766 1032 (by decide +kernel)
include s h eq in
private theorem c231 : Cut (present s) (2^1769) 0 := oneCut s h eq 1769 1032 (by decide +kernel)
include s h eq in
private theorem c232 : Cut (present s) (2^1772) 0 := oneCut s h eq 1772 4174 (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^1775) 0 := oneCut s h eq 1775 4171 (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) (2^1781) 0 := oneCut s h eq 1781 5185 (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^1784) 0 := oneCut s h eq 1784 5138 (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) (2^1787) 0 := oneCut s h eq 1787 5139 (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^1796) 0 := oneCut s h eq 1796 5170 (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^1799) 0 := oneCut s h eq 1799 1088 (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) (2^1829) 0 := oneCut s h eq 1829 5185 (by decide +kernel)
include s h eq in
private theorem c240 : Cut (present s) (2^1832) 0 := oneCut s h eq 1832 5730 (by decide +kernel)
include s h eq in
private theorem c241 : Cut (present s) (2^1835) 0 := oneCut s h eq 1835 1088 (by decide +kernel)
include s h eq in
private theorem c242 : Cut (present s) (2^1838) 0 := oneCut s h eq 1838 5164 (by decide +kernel)
include s h eq in
private theorem c243 : Cut (present s) (2^1841) 0 := oneCut s h eq 1841 5732 (by decide +kernel)
include s h eq in
private theorem c244 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 5172 (by decide +kernel)
include s h eq in
private theorem c245 : Cut (present s) (2^2133) 0 := oneCut s h eq 2133 1088 (by decide +kernel)
include s h eq in
private theorem c246 : Cut (present s) (2^2219) 0 := oneCut s h eq 2219 1088 (by decide +kernel)
include s h eq in
private theorem c247 : Cut (present s) (2^2225) 0 := oneCut s h eq 2225 5164 (by decide +kernel)
include s h eq in
private theorem c248 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 1088 (by decide +kernel)
include s h eq in
private theorem c249 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 5170 (by decide +kernel)
include s h eq in
private theorem c250 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 1088 (by decide +kernel)
include s h eq in
private theorem c251 : Cut (present s) (2^2393) 0 := oneCut s h eq 2393 5164 (by decide +kernel)
include s h eq in
private theorem c252 : Cut (present s) (2^490 ||| 2^491) 0 := pairCut s h eq 491 490 8519810 (by decide +kernel)
include s h eq in
private theorem c253 : Cut (present s) (2^490 ||| 2^725) 0 := pairCut s h eq 725 490 338826418 (by decide +kernel)
include s h eq in
private theorem c254 : Cut (present s) (2^490 ||| 2^1569) 0 := pairCut s h eq 1569 490 469964360 (by decide +kernel)
include s h eq in
private theorem c255 : Cut (present s) (2^490 ||| 2^1570) 0 := pairCut s h eq 1570 490 201332296 (by decide +kernel)
include s h eq in
private theorem c256 : Cut (present s) (2^490 ||| 2^1582) 0 := pairCut s h eq 1582 490 75502668 (by decide +kernel)
include s h eq in
private theorem c257 : Cut (present s) (2^490 ||| 2^1606) 0 := pairCut s h eq 1606 490 338828434 (by decide +kernel)
include s h eq in
private theorem c258 : Cut (present s) (2^490 ||| 2^1642) 0 := pairCut s h eq 1642 490 201333776 (by decide +kernel)
include s h eq in
private theorem c259 : Cut (present s) (2^490 ||| 2^1747) 0 := pairCut s h eq 1747 490 474093128 (by decide +kernel)
include s h eq in
private theorem c260 : Cut (present s) (2^405 ||| 2^490) 0 := pairCut s h eq 405 490 8519810 (by decide +kernel)
include s h eq in
private theorem c261 : Cut (present s) (2^417 ||| 2^490) 0 := pairCut s h eq 417 490 8519810 (by decide +kernel)
include s h eq in
private theorem c262 : Cut (present s) (2^489 ||| 2^490) 0 := pairCut s h eq 489 490 8519810 (by decide +kernel)
include s h eq in
private theorem c263 : Cut (present s) (2^1558 ||| 2^1581) 0 := pairCut s h eq 1581 1558 100670536 (by decide +kernel)
include s h eq in
private theorem c264 : Cut (present s) (2^490 ||| 2^826) 0 := pairCut s h eq 826 490 67247122 (by decide +kernel)
include s h eq in
private theorem c265 : Cut (present s) (2^1558 ||| 2^1583) 0 := pairCut s h eq 1583 1558 370023496 (by decide +kernel)
include s h eq in
private theorem c266 : Cut (present s) (2^490 ||| 2^513) 0 := pairCut s h eq 513 490 8519810 (by decide +kernel)
include s h eq in
private theorem c267 : Cut (present s) (2^509 ||| 2^801) 0 := pairCut s h eq 801 509 470357314 (by decide +kernel)
include s h eq in
private theorem c268 : Cut (present s) (2^939 ||| 2^1558) 0 := pairCut s h eq 939 1558 100668720 (by decide +kernel)
include s h eq in
private theorem c269 : Cut (present s) (2^1032 ||| 2^1558) 0 := pairCut s h eq 1032 1558 100668744 (by decide +kernel)
include s h eq in
private theorem c270 : Cut (present s) (2^509 ||| 2^803) 0 := pairCut s h eq 803 509 201332034 (by decide +kernel)
include s h eq in
private theorem c271 : Cut (present s) (2^509 ||| 2^851) 0 := pairCut s h eq 851 509 75502674 (by decide +kernel)
include s h eq in
private theorem c272 : Cut (present s) (2^509 ||| 2^857) 0 := pairCut s h eq 857 509 338435212 (by decide +kernel)
include s h eq in
private theorem c273 : Cut (present s) (2^509 ||| 2^893) 0 := pairCut s h eq 893 509 201333764 (by decide +kernel)
include s h eq in
private theorem c274 : Cut (present s) (2^509 ||| 2^1034) 0 := pairCut s h eq 1034 509 474486082 (by decide +kernel)
include s h eq in
private theorem c275 : Cut (present s) (2^509 ||| 2^1558 ||| 2^1605) 0 := manyCut s h eq {509,1558,1605} {1,2,4} {2} 1 (by decide +kernel)
include s h eq in
private theorem c276 : Cut (present s) (2^509 ||| 2^1577) 0 := pairCut s h eq 1577 509 67640332 (by decide +kernel)
include s h eq in
private theorem c277 : Cut (present s) (2^509 ||| 2^1583) 0 := pairCut s h eq 1583 509 67640460 (by decide +kernel)
include s h eq in
private theorem c278 : Cut (present s) (2^417 ||| 2^509) 0 := pairCut s h eq 417 509 8913032 (by decide +kernel)
include s h eq in
private theorem c279 : Cut (present s) (2^459 ||| 2^509) 0 := pairCut s h eq 459 509 8913032 (by decide +kernel)
include s h eq in
private theorem c280 : Cut (present s) (2^490 ||| 2^495 ||| 2^509) 0 := manyCut s h eq {490,495,509} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c281 : Cut (present s) (2^507 ||| 2^509) 0 := pairCut s h eq 507 509 8913032 (by decide +kernel)
include s h eq in
private theorem c282 : Cut (present s) (2^509 ||| 2^513) 0 := pairCut s h eq 513 509 8913032 (by decide +kernel)
include s h eq in
private theorem c283 : Cut (present s) (2^490 ||| 2^509 ||| 2^531) 0 := manyCut s h eq {490,509,531} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c284 : Cut (present s) (2^831 ||| 2^833) 0 := pairCut s h eq 831 833 17039620 (by decide +kernel)
include s h eq in
private theorem c285 : Cut (present s) (2^833 ||| 2^855) 0 := pairCut s h eq 855 833 17039620 (by decide +kernel)
include s h eq in
private theorem c286 : Cut (present s) (2^833 ||| 2^939) 0 := pairCut s h eq 939 833 338957620 (by decide +kernel)
include s h eq in
private theorem c287 : Cut (present s) (2^833 ||| 2^1032) 0 := pairCut s h eq 1032 833 83891274 (by decide +kernel)
include s h eq in
private theorem c288 : Cut (present s) (2^790 ||| 2^833) 0 := pairCut s h eq 790 833 17039620 (by decide +kernel)
include s h eq in
private theorem c289 : Cut (present s) (2^808 ||| 2^833) 0 := pairCut s h eq 808 833 17039620 (by decide +kernel)
include s h eq in
private theorem c290 : Cut (present s) (2^832 ||| 2^833) 0 := pairCut s h eq 832 833 17039620 (by decide +kernel)
include s h eq in
private theorem c291 : Cut (present s) (2^509 ||| 2^850) 0 := pairCut s h eq 850 509 75502674 (by decide +kernel)
include s h eq in
private theorem c292 : Cut (present s) (2^833 ||| 2^856) 0 := pairCut s h eq 856 833 17039620 (by decide +kernel)
include s h eq in
private theorem c293 : Cut (present s) (2^833 ||| 2^1595) 0 := pairCut s h eq 1595 833 68163876 (by decide +kernel)
include s h eq in
private theorem c294 : Cut (present s) (2^833 ||| 2^1601) 0 := pairCut s h eq 1601 833 201333792 (by decide +kernel)
include s h eq in
private theorem c295 : Cut (present s) (2^509 ||| 2^1558 ||| 2^1607) 0 := manyCut s h eq {509,1558,1607} {1,2,4} {2} 1 (by decide +kernel)
include s h eq in
private theorem c296 : Cut (present s) (2^833 ||| 2^1613) 0 := pairCut s h eq 1613 833 201333028 (by decide +kernel)
include s h eq in
private theorem c297 : Cut (present s) (2^509 ||| 2^1643) 0 := pairCut s h eq 1643 509 201332876 (by decide +kernel)
include s h eq in
private theorem c298 : Cut (present s) (2^833 ||| 2^1649) 0 := pairCut s h eq 1649 833 338959396 (by decide +kernel)
include s h eq in
private theorem c299 : Cut (present s) (2^833 ||| 2^1655) 0 := pairCut s h eq 1655 833 338959652 (by decide +kernel)
include s h eq in
private theorem c300 : Cut (present s) (2^627 ||| 2^833) 0 := pairCut s h eq 627 833 469834020 (by decide +kernel)
include s h eq in
private theorem c301 : Cut (present s) (2^843 ||| 2^1653) 0 := pairCut s h eq 1653 843 83891748 (by decide +kernel)
include s h eq in
private theorem c302 : Cut (present s) (2^843 ||| 2^1746) 0 := pairCut s h eq 1746 843 83891778 (by decide +kernel)
include s h eq in
private theorem c303 : Cut (present s) (2^833 ||| 2^843 ||| 2^844) 0 := manyCut s h eq {833,843,844} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c304 : Cut (present s) (2^843 ||| 2^850) 0 := pairCut s h eq 850 843 354032706 (by decide +kernel)
include s h eq in
private theorem c305 : Cut (present s) (2^490 ||| 2^892) 0 := pairCut s h eq 892 490 201332882 (by decide +kernel)
include s h eq in
private theorem c306 : Cut (present s) (2^495 ||| 2^843) 0 := pairCut s h eq 495 843 472126500 (by decide +kernel)
include s h eq in
private theorem c307 : Cut (present s) (2^490 ||| 2^802 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {490,802,1557,1558} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c308 : Cut (present s) (2^490 ||| 2^874 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {490,874,1557,1558} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c309 : Cut (present s) (2^490 ||| 2^898 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {490,898,1557,1558} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c310 : Cut (present s) (2^509 ||| 2^916) 0 := pairCut s h eq 916 509 69212300 (by decide +kernel)
include s h eq in
private theorem c311 : Cut (present s) (2^833 ||| 2^843 ||| 2^940) 0 := manyCut s h eq {833,843,940} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c312 : Cut (present s) (2^833 ||| 2^1021) 0 := pairCut s h eq 1021 833 17039620 (by decide +kernel)
include s h eq in
private theorem c313 : Cut (present s) (2^833 ||| 2^1024) 0 := pairCut s h eq 1024 833 17039620 (by decide +kernel)
include s h eq in
private theorem c314 : Cut (present s) (2^833 ||| 2^1033) 0 := pairCut s h eq 1033 833 151000138 (by decide +kernel)
include s h eq in
private theorem c315 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1559) 0 := manyCut s h eq {1557,1558,1559} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c316 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1571) 0 := manyCut s h eq {1557,1558,1571} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c317 : Cut (present s) (2^1557 ||| 2^1583) 0 := pairCut s h eq 1583 1557 370023496 (by decide +kernel)
include s h eq in
private theorem c318 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1607) 0 := manyCut s h eq {1557,1558,1607} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c319 : Cut (present s) (2^531 ||| 2^1557) 0 := pairCut s h eq 531 1557 472912944 (by decide +kernel)
include s h eq in
private theorem c320 : Cut (present s) (2^591 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {591,1557,1558} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c321 : Cut (present s) (2^509 ||| 2^895 ||| 2^1661) 0 := manyCut s h eq {509,895,1661} {3,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c322 : Cut (present s) (2^833 ||| 2^1748) 0 := pairCut s h eq 1748 833 83891274 (by decide +kernel)
include s h eq in
private theorem c323 : Cut (present s) (2^895 ||| 2^1793) 0 := pairCut s h eq 1793 895 355079233 (by decide +kernel)
include s h eq in
private theorem c324 : Cut (present s) (2^808 ||| 2^1599) 0 := pairCut s h eq 808 1599 67377712 (by decide +kernel)
include s h eq in
private theorem c325 : Cut (present s) (2^1033 ||| 2^1599) 0 := pairCut s h eq 1033 1599 100668490 (by decide +kernel)
include s h eq in
private theorem c326 : Cut (present s) (2^1558 ||| 2^1559 ||| 2^1599) 0 := manyCut s h eq {1558,1559,1599} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c327 : Cut (present s) (2^405 ||| 2^1599) 0 := pairCut s h eq 405 1599 201333296 (by decide +kernel)
include s h eq in
private theorem c328 : Cut (present s) (2^447 ||| 2^833 ||| 2^1599) 0 := manyCut s h eq {447,833,1599} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c329 : Cut (present s) (2^531 ||| 2^1599) 0 := pairCut s h eq 531 1599 68164656 (by decide +kernel)
include s h eq in
private theorem c330 : Cut (present s) (2^591 ||| 2^1599) 0 := pairCut s h eq 591 1599 201333296 (by decide +kernel)
include s h eq in
private theorem c331 : Cut (present s) (2^636 ||| 2^833 ||| 2^1599) 0 := manyCut s h eq {636,833,1599} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c332 : Cut (present s) (2^639 ||| 2^833 ||| 2^1599) 0 := manyCut s h eq {639,833,1599} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c333 : Cut (present s) (2^490 ||| 2^509 ||| 2^675) 0 := manyCut s h eq {490,509,675} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c334 : Cut (present s) (2^509 ||| 2^678) 0 := pairCut s h eq 678 509 142611474 (by decide +kernel)
include s h eq in
private theorem c335 : Cut (present s) (2^490 ||| 2^509 ||| 2^687) 0 := manyCut s h eq {490,509,687} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c336 : Cut (present s) (2^509 ||| 2^696) 0 := pairCut s h eq 696 509 8913032 (by decide +kernel)
include s h eq in
private theorem c337 : Cut (present s) (2^723 ||| 2^1599) 0 := pairCut s h eq 723 1599 68165168 (by decide +kernel)
include s h eq in
private theorem c338 : Cut (present s) (2^790 ||| 2^1641) 0 := pairCut s h eq 790 1641 469965360 (by decide +kernel)
include s h eq in
private theorem c339 : Cut (present s) (2^802 ||| 2^1641) 0 := pairCut s h eq 802 1641 339941936 (by decide +kernel)
include s h eq in
private theorem c340 : Cut (present s) (2^490 ||| 2^874 ||| 2^1641) 0 := manyCut s h eq {490,874,1641} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c341 : Cut (present s) (2^490 ||| 2^898 ||| 2^1641) 0 := manyCut s h eq {490,898,1641} {1,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c342 : Cut (present s) (2^490 ||| 2^849 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {490,849,1557,1558} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c343 : Cut (present s) (2^849 ||| 2^1569) 0 := pairCut s h eq 1569 849 336272448 (by decide +kernel)
include s h eq in
private theorem c344 : Cut (present s) (2^849 ||| 2^1599) 0 := pairCut s h eq 1599 849 201333058 (by decide +kernel)
include s h eq in
private theorem c345 : Cut (present s) (2^849 ||| 2^1653) 0 := pairCut s h eq 1653 849 83891748 (by decide +kernel)
include s h eq in
private theorem c346 : Cut (present s) (2^849 ||| 2^1746) 0 := pairCut s h eq 1746 849 337255746 (by decide +kernel)
include s h eq in
private theorem c347 : Cut (present s) (2^891 ||| 2^1569) 0 := pairCut s h eq 1569 891 340334884 (by decide +kernel)
include s h eq in
private theorem c348 : Cut (present s) (2^509 ||| 2^891 ||| 2^1605) 0 := manyCut s h eq {509,891,1605} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c349 : Cut (present s) (2^490 ||| 2^509 ||| 2^891 ||| 2^1558 ||| 2^1641) 0 := manyCut s h eq {490,509,891,1558,1641} {2,3,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c350 : Cut (present s) (2^891 ||| 2^1653) 0 := pairCut s h eq 1653 891 69213476 (by decide +kernel)
include s h eq in
private theorem c351 : Cut (present s) (2^891 ||| 2^1746) 0 := pairCut s h eq 1746 891 83891778 (by decide +kernel)
include s h eq in
private theorem c352 : Cut (present s) (2^826 ||| 2^891) 0 := pairCut s h eq 826 891 151000082 (by decide +kernel)
include s h eq in
private theorem c353 : Cut (present s) (2^891 ||| 2^1571) 0 := pairCut s h eq 1571 891 340334884 (by decide +kernel)
include s h eq in
private theorem c354 : Cut (present s) (2^509 ||| 2^891 ||| 2^1607) 0 := manyCut s h eq {509,891,1607} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c355 : Cut (present s) (2^891 ||| 2^1613) 0 := pairCut s h eq 1613 891 470358308 (by decide +kernel)
include s h eq in
private theorem c356 : Cut (present s) (2^509 ||| 2^891 ||| 2^1661) 0 := manyCut s h eq {509,891,1661} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c357 : Cut (present s) (2^509 ||| 2^891 ||| 2^1664) 0 := manyCut s h eq {509,891,1664} {3,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c358 : Cut (present s) (2^509 ||| 2^891 ||| 2^1667) 0 := manyCut s h eq {509,891,1667} {3,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c359 : Cut (present s) (2^490 ||| 2^509 ||| 2^891 ||| 2^1790) 0 := manyCut s h eq {490,509,891,1790} {2,4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c360 : Cut (present s) (2^490 ||| 2^509 ||| 2^891 ||| 2^1793) 0 := manyCut s h eq {490,509,891,1793} {2,4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c361 : Cut (present s) (2^417 ||| 2^891) 0 := pairCut s h eq 417 891 201333028 (by decide +kernel)
include s h eq in
private theorem c362 : Cut (present s) (2^1559 ||| 2^1581) 0 := pairCut s h eq 1581 1559 100670536 (by decide +kernel)
include s h eq in
private theorem c363 : Cut (present s) (2^1558 ||| 2^1559 ||| 2^1641) 0 := manyCut s h eq {1558,1559,1641} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c364 : Cut (present s) (2^845 ||| 2^849) 0 := pairCut s h eq 849 845 83893314 (by decide +kernel)
include s h eq in
private theorem c365 : Cut (present s) (2^490 ||| 2^845 ||| 2^855) 0 := manyCut s h eq {490,845,855} {2,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c366 : Cut (present s) (2^831 ||| 2^1581) 0 := pairCut s h eq 1581 831 201332296 (by decide +kernel)
include s h eq in
private theorem c367 : Cut (present s) (2^831 ||| 2^1599) 0 := pairCut s h eq 1599 831 201333792 (by decide +kernel)
include s h eq in
private theorem c368 : Cut (present s) (2^831 ||| 2^1653) 0 := pairCut s h eq 1653 831 338959652 (by decide +kernel)
include s h eq in
private theorem c369 : Cut (present s) (2^831 ||| 2^1746) 0 := pairCut s h eq 1746 831 83891274 (by decide +kernel)
include s h eq in
private theorem c370 : Cut (present s) (2^790 ||| 2^831) 0 := pairCut s h eq 790 831 17039620 (by decide +kernel)
include s h eq in
private theorem c371 : Cut (present s) (2^808 ||| 2^831) 0 := pairCut s h eq 808 831 17039620 (by decide +kernel)
include s h eq in
private theorem c372 : Cut (present s) (2^831 ||| 2^832) 0 := pairCut s h eq 832 831 17039620 (by decide +kernel)
include s h eq in
private theorem c373 : Cut (present s) (2^831 ||| 2^844 ||| 2^845) 0 := manyCut s h eq {831,844,845} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c374 : Cut (present s) (2^845 ||| 2^850) 0 := pairCut s h eq 850 845 354032706 (by decide +kernel)
include s h eq in
private theorem c375 : Cut (present s) (2^831 ||| 2^856) 0 := pairCut s h eq 856 831 17039620 (by decide +kernel)
include s h eq in
private theorem c376 : Cut (present s) (2^459 ||| 2^831) 0 := pairCut s h eq 459 831 201333028 (by decide +kernel)
include s h eq in
private theorem c377 : Cut (present s) (2^495 ||| 2^831) 0 := pairCut s h eq 495 831 67378212 (by decide +kernel)
include s h eq in
private theorem c378 : Cut (present s) (2^831 ||| 2^845 ||| 2^940) 0 := manyCut s h eq {831,845,940} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c379 : Cut (present s) (2^831 ||| 2^1021) 0 := pairCut s h eq 1021 831 17039620 (by decide +kernel)
include s h eq in
private theorem c380 : Cut (present s) (2^831 ||| 2^1024) 0 := pairCut s h eq 1024 831 17039620 (by decide +kernel)
include s h eq in
private theorem c381 : Cut (present s) (2^831 ||| 2^1033) 0 := pairCut s h eq 1033 831 151000138 (by decide +kernel)
include s h eq in
private theorem c382 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1601) 0 := manyCut s h eq {1557,1558,1601} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c383 : Cut (present s) (2^447 ||| 2^490 ||| 2^831 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {447,490,831,1557,1558} {3,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c384 : Cut (present s) (2^627 ||| 2^831) 0 := pairCut s h eq 627 831 201333028 (by decide +kernel)
include s h eq in
private theorem c385 : Cut (present s) (2^845 ||| 2^1649) 0 := pairCut s h eq 1649 845 472126500 (by decide +kernel)
include s h eq in
private theorem c386 : Cut (present s) (2^831 ||| 2^1748) 0 := pairCut s h eq 1748 831 83891274 (by decide +kernel)
include s h eq in
private theorem c387 : Cut (present s) (2^417 ||| 2^895) 0 := pairCut s h eq 417 895 344594724 (by decide +kernel)
include s h eq in
private theorem c388 : Cut (present s) (2^447 ||| 2^895) 0 := pairCut s h eq 447 895 412357780 (by decide +kernel)
include s h eq in
private theorem c389 : Cut (present s) (2^636 ||| 2^895) 0 := pairCut s h eq 636 895 338302100 (by decide +kernel)
include s h eq in
private theorem c390 : Cut (present s) (2^639 ||| 2^895) 0 := pairCut s h eq 639 895 355080482 (by decide +kernel)
include s h eq in
private theorem c391 : Cut (present s) (2^687 ||| 2^831) 0 := pairCut s h eq 687 831 67378468 (by decide +kernel)
include s h eq in
private theorem c392 : Cut (present s) (2^490 ||| 2^509 ||| 2^723) 0 := manyCut s h eq {490,509,723} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c393 : Cut (present s) (2^802 ||| 2^843 ||| 2^845) 0 := manyCut s h eq {802,843,845} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c394 : Cut (present s) (2^808 ||| 2^843 ||| 2^845) 0 := manyCut s h eq {808,843,845} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c395 : Cut (present s) (2^832 ||| 2^843 ||| 2^845) 0 := manyCut s h eq {832,843,845} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c396 : Cut (present s) (2^843 ||| 2^844 ||| 2^845) 0 := manyCut s h eq {843,844,845} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c397 : Cut (present s) (2^843 ||| 2^845 ||| 2^856) 0 := manyCut s h eq {843,845,856} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c398 : Cut (present s) (2^843 ||| 2^845 ||| 2^895) 0 := manyCut s h eq {843,845,895} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c399 : Cut (present s) (2^843 ||| 2^845 ||| 2^898) 0 := manyCut s h eq {843,845,898} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c400 : Cut (present s) (2^843 ||| 2^845 ||| 2^940) 0 := manyCut s h eq {843,845,940} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c401 : Cut (present s) (2^843 ||| 2^845 ||| 2^1021) 0 := manyCut s h eq {843,845,1021} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c402 : Cut (present s) (2^843 ||| 2^845 ||| 2^1024) 0 := manyCut s h eq {843,845,1024} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c403 : Cut (present s) (2^843 ||| 2^845 ||| 2^1033) 0 := manyCut s h eq {843,845,1033} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c404 : Cut (present s) (2^509 ||| 2^843 ||| 2^845 ||| 2^1571) 0 := manyCut s h eq {509,843,845,1571} {0,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c405 : Cut (present s) (2^790 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {790,1557,1558} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c406 : Cut (present s) (2^790 ||| 2^1569) 0 := pairCut s h eq 1569 790 469964360 (by decide +kernel)
include s h eq in
private theorem c407 : Cut (present s) (2^790 ||| 2^1605) 0 := pairCut s h eq 1605 790 403117616 (by decide +kernel)
include s h eq in
private theorem c408 : Cut (present s) (2^1595 ||| 2^1599) 0 := pairCut s h eq 1595 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c409 : Cut (present s) (2^1599 ||| 2^1601) 0 := pairCut s h eq 1601 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c410 : Cut (present s) (2^1599 ||| 2^1607) 0 := pairCut s h eq 1607 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c411 : Cut (present s) (2^1599 ||| 2^1613) 0 := pairCut s h eq 1613 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c412 : Cut (present s) (2^509 ||| 2^843 ||| 2^845 ||| 2^1661) 0 := manyCut s h eq {509,843,845,1661} {0,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c413 : Cut (present s) (2^1599 ||| 2^1748) 0 := pairCut s h eq 1748 1599 167777354 (by decide +kernel)
include s h eq in
private theorem c414 : Cut (present s) (2^1599 ||| 2^1790) 0 := pairCut s h eq 1790 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c415 : Cut (present s) (2^1599 ||| 2^1793) 0 := pairCut s h eq 1793 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c416 : Cut (present s) (2^627 ||| 2^790) 0 := pairCut s h eq 627 790 335747334 (by decide +kernel)
include s h eq in
private theorem c417 : Cut (present s) (2^417 ||| 2^1664) 0 := pairCut s h eq 417 1664 344594992 (by decide +kernel)
include s h eq in
private theorem c418 : Cut (present s) (2^447 ||| 2^1664) 0 := pairCut s h eq 447 1664 412357780 (by decide +kernel)
include s h eq in
private theorem c419 : Cut (present s) (2^636 ||| 2^1664) 0 := pairCut s h eq 636 1664 338302100 (by decide +kernel)
include s h eq in
private theorem c420 : Cut (present s) (2^639 ||| 2^1664) 0 := pairCut s h eq 639 1664 371857960 (by decide +kernel)
include s h eq in
private theorem c421 : Cut (present s) (2^675 ||| 2^790) 0 := pairCut s h eq 675 790 474028294 (by decide +kernel)
include s h eq in
private theorem c422 : Cut (present s) (2^696 ||| 2^790) 0 := pairCut s h eq 696 790 352720456 (by decide +kernel)
include s h eq in
private theorem c423 : Cut (present s) (2^874 ||| 2^1569) 0 := pairCut s h eq 1569 874 469964360 (by decide +kernel)
include s h eq in
private theorem c424 : Cut (present s) (2^490 ||| 2^509 ||| 2^845 ||| 2^891 ||| 2^1641) 0 := manyCut s h eq {490,509,845,891,1641} {1,2,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c425 : Cut (present s) (2^802 ||| 2^845 ||| 2^891) 0 := manyCut s h eq {802,845,891} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c426 : Cut (present s) (2^459 ||| 2^891) 0 := pairCut s h eq 459 891 201333028 (by decide +kernel)
include s h eq in
private theorem c427 : Cut (present s) (2^495 ||| 2^891) 0 := pairCut s h eq 495 891 338435108 (by decide +kernel)
include s h eq in
private theorem c428 : Cut (present s) (2^507 ||| 2^891) 0 := pairCut s h eq 507 891 201333764 (by decide +kernel)
include s h eq in
private theorem c429 : Cut (present s) (2^808 ||| 2^845 ||| 2^891) 0 := manyCut s h eq {808,845,891} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c430 : Cut (present s) (2^844 ||| 2^845 ||| 2^891) 0 := manyCut s h eq {844,845,891} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c431 : Cut (present s) (2^850 ||| 2^891) 0 := pairCut s h eq 850 891 151000146 (by decide +kernel)
include s h eq in
private theorem c432 : Cut (present s) (2^490 ||| 2^845 ||| 2^856) 0 := manyCut s h eq {490,845,856} {2,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c433 : Cut (present s) (2^874 ||| 2^891) 0 := pairCut s h eq 874 891 18874656 (by decide +kernel)
include s h eq in
private theorem c434 : Cut (present s) (2^891 ||| 2^892) 0 := pairCut s h eq 892 891 18874656 (by decide +kernel)
include s h eq in
private theorem c435 : Cut (present s) (2^891 ||| 2^895) 0 := pairCut s h eq 895 891 18874656 (by decide +kernel)
include s h eq in
private theorem c436 : Cut (present s) (2^891 ||| 2^898) 0 := pairCut s h eq 898 891 18874656 (by decide +kernel)
include s h eq in
private theorem c437 : Cut (present s) (2^891 ||| 2^916) 0 := pairCut s h eq 916 891 18874656 (by decide +kernel)
include s h eq in
private theorem c438 : Cut (present s) (2^891 ||| 2^940) 0 := pairCut s h eq 940 891 18874656 (by decide +kernel)
include s h eq in
private theorem c439 : Cut (present s) (2^845 ||| 2^891 ||| 2^1033) 0 := manyCut s h eq {845,891,1033} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c440 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1595) 0 := manyCut s h eq {1557,1558,1595} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c441 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1655) 0 := manyCut s h eq {1557,1558,1655} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c442 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1748) 0 := manyCut s h eq {1557,1558,1748} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c443 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1790) 0 := manyCut s h eq {1557,1558,1790} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c444 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1793) 0 := manyCut s h eq {1557,1558,1793} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c445 : Cut (present s) (2^845 ||| 2^1558 ||| 2^1655) 0 := manyCut s h eq {845,1558,1655} {1,2,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c446 : Cut (present s) (2^801 ||| 2^941) 0 := pairCut s h eq 801 941 83892276 (by decide +kernel)
include s h eq in
private theorem c447 : Cut (present s) (2^831 ||| 2^941) 0 := pairCut s h eq 831 941 83892532 (by decide +kernel)
include s h eq in
private theorem c448 : Cut (present s) (2^843 ||| 2^941 ||| 2^1558) 0 := manyCut s h eq {843,941,1558} {3,4,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c449 : Cut (present s) (2^849 ||| 2^941) 0 := pairCut s h eq 849 941 289018170 (by decide +kernel)
include s h eq in
private theorem c450 : Cut (present s) (2^855 ||| 2^941) 0 := pairCut s h eq 855 941 272371772 (by decide +kernel)
include s h eq in
private theorem c451 : Cut (present s) (2^891 ||| 2^941) 0 := pairCut s h eq 891 941 18874656 (by decide +kernel)
include s h eq in
private theorem c452 : Cut (present s) (2^939 ||| 2^941) 0 := pairCut s h eq 939 941 3145776 (by decide +kernel)
include s h eq in
private theorem c453 : Cut (present s) (2^593 ||| 2^941) 0 := pairCut s h eq 941 593 403248432 (by decide +kernel)
include s h eq in
private theorem c454 : Cut (present s) (2^593 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {593,1557,1558} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c455 : Cut (present s) (2^593 ||| 2^1599) 0 := pairCut s h eq 1599 593 469833264 (by decide +kernel)
include s h eq in
private theorem c456 : Cut (present s) (2^593 ||| 2^1605) 0 := pairCut s h eq 1605 593 474027058 (by decide +kernel)
include s h eq in
private theorem c457 : Cut (present s) (2^593 ||| 2^1641) 0 := pairCut s h eq 1641 593 474027568 (by decide +kernel)
include s h eq in
private theorem c458 : Cut (present s) (2^593 ||| 2^1653) 0 := pairCut s h eq 1653 593 470095408 (by decide +kernel)
include s h eq in
private theorem c459 : Cut (present s) (2^593 ||| 2^1746) 0 := pairCut s h eq 1746 593 71309321 (by decide +kernel)
include s h eq in
private theorem c460 : Cut (present s) (2^629 ||| 2^831) 0 := pairCut s h eq 831 629 469832996 (by decide +kernel)
include s h eq in
private theorem c461 : Cut (present s) (2^629 ||| 2^855) 0 := pairCut s h eq 855 629 474027052 (by decide +kernel)
include s h eq in
private theorem c462 : Cut (present s) (2^629 ||| 2^891) 0 := pairCut s h eq 891 629 474027300 (by decide +kernel)
include s h eq in
private theorem c463 : Cut (present s) (2^629 ||| 2^939) 0 := pairCut s h eq 939 629 470881572 (by decide +kernel)
include s h eq in
private theorem c464 : Cut (present s) (2^629 ||| 2^1032) 0 := pairCut s h eq 1032 629 71309315 (by decide +kernel)
include s h eq in
private theorem c465 : Cut (present s) (2^629 ||| 2^833) 0 := pairCut s h eq 833 629 201332004 (by decide +kernel)
include s h eq in
private theorem c466 : Cut (present s) (2^629 ||| 2^851) 0 := pairCut s h eq 851 629 71314515 (by decide +kernel)
include s h eq in
private theorem c467 : Cut (present s) (2^629 ||| 2^857) 0 := pairCut s h eq 857 629 75502636 (by decide +kernel)
include s h eq in
private theorem c468 : Cut (present s) (2^629 ||| 2^893) 0 := pairCut s h eq 893 629 469832996 (by decide +kernel)
include s h eq in
private theorem c469 : Cut (present s) (2^629 ||| 2^941) 0 := pairCut s h eq 941 629 201332004 (by decide +kernel)
include s h eq in
private theorem c470 : Cut (present s) (2^629 ||| 2^1034) 0 := pairCut s h eq 1034 629 71309315 (by decide +kernel)
include s h eq in
private theorem c471 : Cut (present s) (2^447 ||| 2^629) 0 := pairCut s h eq 447 629 9437328 (by decide +kernel)
include s h eq in
private theorem c472 : Cut (present s) (2^459 ||| 2^629) 0 := pairCut s h eq 459 629 9437328 (by decide +kernel)
include s h eq in
private theorem c473 : Cut (present s) (2^495 ||| 2^629) 0 := pairCut s h eq 495 629 142611492 (by decide +kernel)
include s h eq in
private theorem c474 : Cut (present s) (2^531 ||| 2^629) 0 := pairCut s h eq 531 629 9437328 (by decide +kernel)
include s h eq in
private theorem c475 : Cut (present s) (2^591 ||| 2^629) 0 := pairCut s h eq 591 629 339811329 (by decide +kernel)
include s h eq in
private theorem c476 : Cut (present s) (2^627 ||| 2^629) 0 := pairCut s h eq 627 629 271323180 (by decide +kernel)
include s h eq in
private theorem c477 : Cut (present s) (2^629 ||| 2^636) 0 := pairCut s h eq 636 629 9437328 (by decide +kernel)
include s h eq in
private theorem c478 : Cut (present s) (2^629 ||| 2^639) 0 := pairCut s h eq 639 629 9437328 (by decide +kernel)
include s h eq in
private theorem c479 : Cut (present s) (2^629 ||| 2^675) 0 := pairCut s h eq 675 629 339811329 (by decide +kernel)
include s h eq in
private theorem c480 : Cut (present s) (2^490 ||| 2^678) 0 := pairCut s h eq 678 490 8519810 (by decide +kernel)
include s h eq in
private theorem c481 : Cut (present s) (2^629 ||| 2^687) 0 := pairCut s h eq 687 629 406918188 (by decide +kernel)
include s h eq in
private theorem c482 : Cut (present s) (2^629 ||| 2^696) 0 := pairCut s h eq 696 629 142611468 (by decide +kernel)
include s h eq in
private theorem c483 : Cut (present s) (2^629 ||| 2^723) 0 := pairCut s h eq 723 629 9437328 (by decide +kernel)
include s h eq in
private theorem c484 : Cut (present s) (2^507 ||| 2^801) 0 := pairCut s h eq 801 507 201332034 (by decide +kernel)
include s h eq in
private theorem c485 : Cut (present s) (2^507 ||| 2^849) 0 := pairCut s h eq 849 507 201331794 (by decide +kernel)
include s h eq in
private theorem c486 : Cut (present s) (2^507 ||| 2^803) 0 := pairCut s h eq 803 507 470357314 (by decide +kernel)
include s h eq in
private theorem c487 : Cut (present s) (2^629 ||| 2^843 ||| 2^845) 0 := manyCut s h eq {629,843,845} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c488 : Cut (present s) (2^843 ||| 2^851) 0 := pairCut s h eq 851 843 83893314 (by decide +kernel)
include s h eq in
private theorem c489 : Cut (present s) (2^677 ||| 2^849) 0 := pairCut s h eq 849 677 71308562 (by decide +kernel)
include s h eq in
private theorem c490 : Cut (present s) (2^490 ||| 2^677 ||| 2^855) 0 := manyCut s h eq {490,677,855} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c491 : Cut (present s) (2^677 ||| 2^851) 0 := pairCut s h eq 851 677 71308562 (by decide +kernel)
include s h eq in
private theorem c492 : Cut (present s) (2^677 ||| 2^857) 0 := pairCut s h eq 857 677 75502860 (by decide +kernel)
include s h eq in
private theorem c493 : Cut (present s) (2^677 ||| 2^1581) 0 := pairCut s h eq 1581 677 71308812 (by decide +kernel)
include s h eq in
private theorem c494 : Cut (present s) (2^677 ||| 2^1558 ||| 2^1605) 0 := manyCut s h eq {677,1558,1605} {1,2,4} {2} 1 (by decide +kernel)
include s h eq in
private theorem c495 : Cut (present s) (2^490 ||| 2^677 ||| 2^1641) 0 := manyCut s h eq {490,677,1641} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c496 : Cut (present s) (2^677 ||| 2^790) 0 := pairCut s h eq 790 677 474027270 (by decide +kernel)
include s h eq in
private theorem c497 : Cut (present s) (2^677 ||| 2^808) 0 := pairCut s h eq 808 677 474027020 (by decide +kernel)
include s h eq in
private theorem c498 : Cut (present s) (2^677 ||| 2^826) 0 := pairCut s h eq 826 677 339940370 (by decide +kernel)
include s h eq in
private theorem c499 : Cut (present s) (2^490 ||| 2^850) 0 := pairCut s h eq 850 490 67247250 (by decide +kernel)
include s h eq in
private theorem c500 : Cut (present s) (2^490 ||| 2^677 ||| 2^856) 0 := manyCut s h eq {490,677,856} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c501 : Cut (present s) (2^490 ||| 2^677 ||| 2^874) 0 := manyCut s h eq {490,677,874} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c502 : Cut (present s) (2^677 ||| 2^1577) 0 := pairCut s h eq 1577 677 340333580 (by decide +kernel)
include s h eq in
private theorem c503 : Cut (present s) (2^677 ||| 2^1595) 0 := pairCut s h eq 1595 677 469832722 (by decide +kernel)
include s h eq in
private theorem c504 : Cut (present s) (2^677 ||| 2^1558 ||| 2^1607) 0 := manyCut s h eq {677,1558,1607} {1,2,4} {2} 1 (by decide +kernel)
include s h eq in
private theorem c505 : Cut (present s) (2^677 ||| 2^1613) 0 := pairCut s h eq 1613 677 469833240 (by decide +kernel)
include s h eq in
private theorem c506 : Cut (present s) (2^490 ||| 2^677 ||| 2^1643) 0 := manyCut s h eq {490,677,1643} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c507 : Cut (present s) (2^490 ||| 2^1649) 0 := pairCut s h eq 1649 490 69212306 (by decide +kernel)
include s h eq in
private theorem c508 : Cut (present s) (2^490 ||| 2^495 ||| 2^677) 0 := manyCut s h eq {490,495,677} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c509 : Cut (present s) (2^490 ||| 2^507 ||| 2^677) 0 := manyCut s h eq {490,507,677} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c510 : Cut (present s) (2^490 ||| 2^531 ||| 2^677) 0 := manyCut s h eq {490,531,677} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c511 : Cut (present s) (2^591 ||| 2^677) 0 := pairCut s h eq 591 677 339811329 (by decide +kernel)
include s h eq in
private theorem c512 : Cut (present s) (2^627 ||| 2^677) 0 := pairCut s h eq 627 677 339811329 (by decide +kernel)
include s h eq in
private theorem c513 : Cut (present s) (2^636 ||| 2^677) 0 := pairCut s h eq 636 677 75506718 (by decide +kernel)
include s h eq in
private theorem c514 : Cut (present s) (2^675 ||| 2^677) 0 := pairCut s h eq 675 677 339811329 (by decide +kernel)
include s h eq in
private theorem c515 : Cut (present s) (2^677 ||| 2^678) 0 := pairCut s h eq 678 677 350360594 (by decide +kernel)
include s h eq in
private theorem c516 : Cut (present s) (2^677 ||| 2^687) 0 := pairCut s h eq 687 677 341908481 (by decide +kernel)
include s h eq in
private theorem c517 : Cut (present s) (2^677 ||| 2^696) 0 := pairCut s h eq 696 677 350753804 (by decide +kernel)
include s h eq in
private theorem c518 : Cut (present s) (2^677 ||| 2^723) 0 := pairCut s h eq 723 677 341908481 (by decide +kernel)
include s h eq in
private theorem c519 : Cut (present s) (2^447 ||| 2^849) 0 := pairCut s h eq 849 447 201332034 (by decide +kernel)
include s h eq in
private theorem c520 : Cut (present s) (2^447 ||| 2^851) 0 := pairCut s h eq 851 447 75502914 (by decide +kernel)
include s h eq in
private theorem c521 : Cut (present s) (2^447 ||| 2^1581) 0 := pairCut s h eq 1581 447 201332296 (by decide +kernel)
include s h eq in
private theorem c522 : Cut (present s) (2^801 ||| 2^1034) 0 := pairCut s h eq 1034 801 340399434 (by decide +kernel)
include s h eq in
private theorem c523 : Cut (present s) (2^490 ||| 2^801 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {490,801,1557,1558} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c524 : Cut (present s) (2^801 ||| 2^1569) 0 := pairCut s h eq 1569 801 271847476 (by decide +kernel)
include s h eq in
private theorem c525 : Cut (present s) (2^801 ||| 2^1581) 0 := pairCut s h eq 1581 801 67640384 (by decide +kernel)
include s h eq in
private theorem c526 : Cut (present s) (2^801 ||| 2^1605) 0 := pairCut s h eq 1605 801 407049776 (by decide +kernel)
include s h eq in
private theorem c527 : Cut (present s) (2^801 ||| 2^1641) 0 := pairCut s h eq 1641 801 407049776 (by decide +kernel)
include s h eq in
private theorem c528 : Cut (present s) (2^801 ||| 2^1653) 0 := pairCut s h eq 1653 801 83891252 (by decide +kernel)
include s h eq in
private theorem c529 : Cut (present s) (2^801 ||| 2^1746) 0 := pairCut s h eq 1746 801 340401474 (by decide +kernel)
include s h eq in
private theorem c530 : Cut (present s) (2^790 ||| 2^801) 0 := pairCut s h eq 790 801 16908546 (by decide +kernel)
include s h eq in
private theorem c531 : Cut (present s) (2^801 ||| 2^802) 0 := pairCut s h eq 802 801 271847476 (by decide +kernel)
include s h eq in
private theorem c532 : Cut (present s) (2^490 ||| 2^801 ||| 2^1558 ||| 2^1559) 0 := manyCut s h eq {490,801,1558,1559} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c533 : Cut (present s) (2^801 ||| 2^1571) 0 := pairCut s h eq 1571 801 271847476 (by decide +kernel)
include s h eq in
private theorem c534 : Cut (present s) (2^801 ||| 2^1577) 0 := pairCut s h eq 1577 801 67639618 (by decide +kernel)
include s h eq in
private theorem c535 : Cut (present s) (2^447 ||| 2^832 ||| 2^1599) 0 := manyCut s h eq {447,832,1599} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c536 : Cut (present s) (2^801 ||| 2^1655) 0 := pairCut s h eq 1655 801 83891252 (by decide +kernel)
include s h eq in
private theorem c537 : Cut (present s) (2^801 ||| 2^1661) 0 := pairCut s h eq 1661 801 470358338 (by decide +kernel)
include s h eq in
private theorem c538 : Cut (present s) (2^801 ||| 2^1664) 0 := pairCut s h eq 1664 801 474617392 (by decide +kernel)
include s h eq in
private theorem c539 : Cut (present s) (2^490 ||| 2^801 ||| 2^1558 ||| 2^1667) 0 := manyCut s h eq {490,801,1558,1667} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c540 : Cut (present s) (2^831 ||| 2^857) 0 := pairCut s h eq 857 831 17039620 (by decide +kernel)
include s h eq in
private theorem c541 : Cut (present s) (2^831 ||| 2^1034) 0 := pairCut s h eq 1034 831 83891274 (by decide +kernel)
include s h eq in
private theorem c542 : Cut (present s) (2^447 ||| 2^831 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {447,831,1557,1558} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c543 : Cut (present s) (2^447 ||| 2^831 ||| 2^1605) 0 := manyCut s h eq {447,831,1605} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c544 : Cut (present s) (2^490 ||| 2^803 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {490,803,1557,1558} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c545 : Cut (present s) (2^941 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {941,1557,1558} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c546 : Cut (present s) (2^490 ||| 2^1034 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {490,1034,1557,1558} {3,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c547 : Cut (present s) (2^916 ||| 2^1558) 0 := pairCut s h eq 916 1558 472912944 (by decide +kernel)
include s h eq in
private theorem c548 : Cut (present s) (2^940 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {940,1557,1558} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c549 : Cut (present s) (2^802 ||| 2^843 ||| 2^893) 0 := manyCut s h eq {802,843,893} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c550 : Cut (present s) (2^826 ||| 2^893) 0 := pairCut s h eq 826 893 151000082 (by decide +kernel)
include s h eq in
private theorem c551 : Cut (present s) (2^843 ||| 2^844 ||| 2^893) 0 := manyCut s h eq {843,844,893} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c552 : Cut (present s) (2^874 ||| 2^893) 0 := pairCut s h eq 874 893 18874656 (by decide +kernel)
include s h eq in
private theorem c553 : Cut (present s) (2^893 ||| 2^895) 0 := pairCut s h eq 895 893 18874656 (by decide +kernel)
include s h eq in
private theorem c554 : Cut (present s) (2^893 ||| 2^898) 0 := pairCut s h eq 898 893 18874656 (by decide +kernel)
include s h eq in
private theorem c555 : Cut (present s) (2^893 ||| 2^916) 0 := pairCut s h eq 916 893 18874656 (by decide +kernel)
include s h eq in
private theorem c556 : Cut (present s) (2^893 ||| 2^940) 0 := pairCut s h eq 940 893 18874656 (by decide +kernel)
include s h eq in
private theorem c557 : Cut (present s) (2^843 ||| 2^893 ||| 2^1033) 0 := manyCut s h eq {843,893,1033} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c558 : Cut (present s) (2^893 ||| 2^1571) 0 := pairCut s h eq 1571 893 340334884 (by decide +kernel)
include s h eq in
private theorem c559 : Cut (present s) (2^447 ||| 2^893 ||| 2^1607) 0 := manyCut s h eq {447,893,1607} {1,2,4} {0} 1 (by decide +kernel)
include s h eq in
private theorem c560 : Cut (present s) (2^893 ||| 2^1613) 0 := pairCut s h eq 1613 893 201333028 (by decide +kernel)
include s h eq in
private theorem c561 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1643) 0 := manyCut s h eq {1557,1558,1643} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c562 : Cut (present s) (2^893 ||| 2^1649) 0 := pairCut s h eq 1649 893 69213220 (by decide +kernel)
include s h eq in
private theorem c563 : Cut (present s) (2^893 ||| 2^1655) 0 := pairCut s h eq 1655 893 69213476 (by decide +kernel)
include s h eq in
private theorem c564 : Cut (present s) (2^447 ||| 2^893 ||| 2^1661) 0 := manyCut s h eq {447,893,1661} {1,2,4} {0} 1 (by decide +kernel)
include s h eq in
private theorem c565 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1667) 0 := manyCut s h eq {1557,1558,1667} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c566 : Cut (present s) (2^677 ||| 2^1793) 0 := pairCut s h eq 1793 677 71310401 (by decide +kernel)
include s h eq in
private theorem c567 : Cut (present s) (2^447 ||| 2^843 ||| 2^845 ||| 2^1599) 0 := manyCut s h eq {447,843,845,1599} {1,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c568 : Cut (present s) (2^447 ||| 2^898 ||| 2^1599) 0 := manyCut s h eq {447,898,1599} {1,3,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c569 : Cut (present s) (2^843 ||| 2^940 ||| 2^1558) 0 := manyCut s h eq {843,940,1558} {3,4,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c570 : Cut (present s) (2^447 ||| 2^1021 ||| 2^1599) 0 := manyCut s h eq {447,1021,1599} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c571 : Cut (present s) (2^447 ||| 2^1024 ||| 2^1599) 0 := manyCut s h eq {447,1024,1599} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c572 : Cut (present s) (2^802 ||| 2^803) 0 := pairCut s h eq 803 802 271847476 (by decide +kernel)
include s h eq in
private theorem c573 : Cut (present s) (2^802 ||| 2^941) 0 := pairCut s h eq 941 802 83891252 (by decide +kernel)
include s h eq in
private theorem c574 : Cut (present s) (2^802 ||| 2^1034) 0 := pairCut s h eq 1034 802 340399434 (by decide +kernel)
include s h eq in
private theorem c575 : Cut (present s) (2^851 ||| 2^891) 0 := pairCut s h eq 851 891 83891282 (by decide +kernel)
include s h eq in
private theorem c576 : Cut (present s) (2^857 ||| 2^891) 0 := pairCut s h eq 857 891 338433324 (by decide +kernel)
include s h eq in
private theorem c577 : Cut (present s) (2^891 ||| 2^893) 0 := pairCut s h eq 893 891 18874656 (by decide +kernel)
include s h eq in
private theorem c578 : Cut (present s) (2^447 ||| 2^891 ||| 2^1605) 0 := manyCut s h eq {447,891,1605} {1,2,4} {0} 1 (by decide +kernel)
include s h eq in
private theorem c579 : Cut (present s) (2^447 ||| 2^833 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {447,833,1557,1558} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c580 : Cut (present s) (2^447 ||| 2^891 ||| 2^1607) 0 := manyCut s h eq {447,891,1607} {1,2,4} {0} 1 (by decide +kernel)
include s h eq in
private theorem c581 : Cut (present s) (2^447 ||| 2^891 ||| 2^1661) 0 := manyCut s h eq {447,891,1661} {1,2,4} {0} 1 (by decide +kernel)
include s h eq in
private theorem c582 : Cut (present s) (2^490 ||| 2^677 ||| 2^803 ||| 2^891 ||| 2^1599) 0 := manyCut s h eq {490,677,803,891,1599} {2,4} {2} 1 (by decide +kernel)
include s h eq in
private theorem c583 : Cut (present s) (2^447 ||| 2^490 ||| 2^1034 ||| 2^1558 ||| 2^1599) 0 := manyCut s h eq {447,490,1034,1558,1599} {3,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c584 : Cut (present s) (2^1558 ||| 2^1599 ||| 2^1655) 0 := manyCut s h eq {1558,1599,1655} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c585 : Cut (present s) (2^459 ||| 2^801) 0 := pairCut s h eq 801 459 201332034 (by decide +kernel)
include s h eq in
private theorem c586 : Cut (present s) (2^459 ||| 2^855) 0 := pairCut s h eq 855 459 345773348 (by decide +kernel)
include s h eq in
private theorem c587 : Cut (present s) (2^459 ||| 2^939) 0 := pairCut s h eq 939 459 404296996 (by decide +kernel)
include s h eq in
private theorem c588 : Cut (present s) (2^459 ||| 2^1032) 0 := pairCut s h eq 1032 459 412620098 (by decide +kernel)
include s h eq in
private theorem c589 : Cut (present s) (2^459 ||| 2^803) 0 := pairCut s h eq 803 459 470357314 (by decide +kernel)
include s h eq in
private theorem c590 : Cut (present s) (2^459 ||| 2^843 ||| 2^845) 0 := manyCut s h eq {459,843,845} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c591 : Cut (present s) (2^459 ||| 2^893) 0 := pairCut s h eq 893 459 470357284 (by decide +kernel)
include s h eq in
private theorem c592 : Cut (present s) (2^459 ||| 2^941) 0 := pairCut s h eq 941 459 404296996 (by decide +kernel)
include s h eq in
private theorem c593 : Cut (present s) (2^459 ||| 2^1034) 0 := pairCut s h eq 1034 459 412620098 (by decide +kernel)
include s h eq in
private theorem c594 : Cut (present s) (2^459 ||| 2^833 ||| 2^843 ||| 2^1599) 0 := manyCut s h eq {459,833,843,1599} {1,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c595 : Cut (present s) (2^10 ||| 2^1661) 0 := pairCut s h eq 10 1661 469834280 (by decide +kernel)
include s h eq in
private theorem c596 : Cut (present s) (2^16 ||| 2^1661) 0 := pairCut s h eq 16 1661 469834280 (by decide +kernel)
include s h eq in
private theorem c597 : Cut (present s) (2^19 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {19,1557,1558} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c598 : Cut (present s) (2^22 ||| 2^1558) 0 := pairCut s h eq 22 1558 201333761 (by decide +kernel)
include s h eq in
private theorem c599 : Cut (present s) (2^28 ||| 2^833) 0 := pairCut s h eq 28 833 469834020 (by decide +kernel)
include s h eq in
private theorem c600 : Cut (present s) (2^31 ||| 2^895) 0 := pairCut s h eq 31 895 201333028 (by decide +kernel)
include s h eq in
private theorem c601 : Cut (present s) (2^34 ||| 2^895) 0 := pairCut s h eq 34 895 201331777 (by decide +kernel)
include s h eq in
private theorem c602 : Cut (present s) (2^40 ||| 2^895) 0 := pairCut s h eq 40 895 470554914 (by decide +kernel)
include s h eq in
private theorem c603 : Cut (present s) (2^46 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {46,1557,1558} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c604 : Cut (present s) (2^52 ||| 2^1661) 0 := pairCut s h eq 52 1661 469834280 (by decide +kernel)
include s h eq in
private theorem c605 : Cut (present s) (2^58 ||| 2^895) 0 := pairCut s h eq 58 895 470948132 (by decide +kernel)
include s h eq in
private theorem c606 : Cut (present s) (2^61 ||| 2^459 ||| 2^833 ||| 2^843) 0 := manyCut s h eq {61,459,833,843} {1,5,6} {2} 2 (by decide +kernel)
include s h eq in
private theorem c607 : Cut (present s) (2^64 ||| 2^459 ||| 2^833 ||| 2^843) 0 := manyCut s h eq {64,459,833,843} {1,5,6} {2} 2 (by decide +kernel)
include s h eq in
private theorem c608 : Cut (present s) (2^70 ||| 2^490) 0 := pairCut s h eq 70 490 75504786 (by decide +kernel)
include s h eq in
private theorem c609 : Cut (present s) (2^73 ||| 2^459 ||| 2^843) 0 := manyCut s h eq {73,459,843} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c610 : Cut (present s) (2^76 ||| 2^833) 0 := pairCut s h eq 76 833 469834020 (by decide +kernel)
include s h eq in
private theorem c611 : Cut (present s) (2^82 ||| 2^1661) 0 := pairCut s h eq 82 1661 470357138 (by decide +kernel)
include s h eq in
private theorem c612 : Cut (present s) (2^88 ||| 2^895) 0 := pairCut s h eq 88 895 470554914 (by decide +kernel)
include s h eq in
private theorem c613 : Cut (present s) (2^100 ||| 2^459) 0 := pairCut s h eq 100 459 469833880 (by decide +kernel)
include s h eq in
private theorem c614 : Cut (present s) (2^103 ||| 2^490) 0 := pairCut s h eq 103 490 201333776 (by decide +kernel)
include s h eq in
private theorem c615 : Cut (present s) (2^106 ||| 2^490) 0 := pairCut s h eq 106 490 201333761 (by decide +kernel)
include s h eq in
private theorem c616 : Cut (present s) (2^112 ||| 2^490) 0 := pairCut s h eq 112 490 201332882 (by decide +kernel)
include s h eq in
private theorem c617 : Cut (present s) (2^115 ||| 2^895) 0 := pairCut s h eq 115 895 338041126 (by decide +kernel)
include s h eq in
private theorem c618 : Cut (present s) (2^118 ||| 2^895) 0 := pairCut s h eq 118 895 354818342 (by decide +kernel)
include s h eq in
private theorem c619 : Cut (present s) (2^121 ||| 2^895) 0 := pairCut s h eq 121 895 201333764 (by decide +kernel)
include s h eq in
private theorem c620 : Cut (present s) (2^124 ||| 2^490) 0 := pairCut s h eq 124 490 201332882 (by decide +kernel)
include s h eq in
private theorem c621 : Cut (present s) (2^127 ||| 2^895) 0 := pairCut s h eq 127 895 405412868 (by decide +kernel)
include s h eq in
private theorem c622 : Cut (present s) (2^130 ||| 2^490 ||| 2^895) 0 := manyCut s h eq {130,490,895} {1,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c623 : Cut (present s) (2^148 ||| 2^1558) 0 := pairCut s h eq 148 1558 469832752 (by decide +kernel)
include s h eq in
private theorem c624 : Cut (present s) (2^172 ||| 2^459 ||| 2^843) 0 := manyCut s h eq {172,459,843} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c625 : Cut (present s) (2^199 ||| 2^895) 0 := pairCut s h eq 199 895 469898241 (by decide +kernel)
include s h eq in
private theorem c626 : Cut (present s) (2^205 ||| 2^1661) 0 := pairCut s h eq 205 1661 336140840 (by decide +kernel)
include s h eq in
private theorem c627 : Cut (present s) (2^211 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {211,1557,1558} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c628 : Cut (present s) (2^217 ||| 2^895) 0 := pairCut s h eq 217 895 474485761 (by decide +kernel)
include s h eq in
private theorem c629 : Cut (present s) (2^241 ||| 2^459 ||| 2^677 ||| 2^895) 0 := manyCut s h eq {241,459,677,895} {1,2,3,5} {1} 2 (by decide +kernel)
include s h eq in
private theorem c630 : Cut (present s) (2^253 ||| 2^1661) 0 := pairCut s h eq 253 1661 371726888 (by decide +kernel)
include s h eq in
private theorem c631 : Cut (present s) (2^256 ||| 2^1661) 0 := pairCut s h eq 256 1661 474028584 (by decide +kernel)
include s h eq in
private theorem c632 : Cut (present s) (2^265 ||| 2^895) 0 := pairCut s h eq 265 895 474487074 (by decide +kernel)
include s h eq in
private theorem c633 : Cut (present s) (2^289 ||| 2^895) 0 := pairCut s h eq 289 895 488641537 (by decide +kernel)
include s h eq in
private theorem c634 : Cut (present s) (2^295 ||| 2^490 ||| 2^895) 0 := manyCut s h eq {295,490,895} {1,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c635 : Cut (present s) (2^301 ||| 2^490) 0 := pairCut s h eq 301 490 472127634 (by decide +kernel)
include s h eq in
private theorem c636 : Cut (present s) (2^304 ||| 2^895) 0 := pairCut s h eq 304 895 409211969 (by decide +kernel)
include s h eq in
private theorem c637 : Cut (present s) (2^307 ||| 2^895) 0 := pairCut s h eq 307 895 338040102 (by decide +kernel)
include s h eq in
private theorem c638 : Cut (present s) (2^313 ||| 2^895 ||| 2^1661) 0 := manyCut s h eq {313,895,1661} {3,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c639 : Cut (present s) (2^340 ||| 2^895) 0 := pairCut s h eq 340 895 472912961 (by decide +kernel)
include s h eq in
private theorem c640 : Cut (present s) (2^639 ||| 2^832 ||| 2^1599) 0 := manyCut s h eq {639,832,1599} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c641 : Cut (present s) (2^639 ||| 2^831 ||| 2^1601) 0 := manyCut s h eq {639,831,1601} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c642 : Cut (present s) (2^639 ||| 2^893 ||| 2^1661) 0 := manyCut s h eq {639,893,1661} {1,2,4} {0} 1 (by decide +kernel)
include s h eq in
private theorem c643 : Cut (present s) (2^639 ||| 2^831 ||| 2^1667) 0 := manyCut s h eq {639,831,1667} {1,3,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c644 : Cut (present s) (2^639 ||| 2^831 ||| 2^1790) 0 := manyCut s h eq {639,831,1790} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c645 : Cut (present s) (2^639 ||| 2^1793) 0 := pairCut s h eq 1793 639 71310401 (by decide +kernel)
include s h eq in
private theorem c646 : Cut (present s) (2^803 ||| 2^1661) 0 := pairCut s h eq 803 1661 201332034 (by decide +kernel)
include s h eq in
private theorem c647 : Cut (present s) (2^639 ||| 2^898 ||| 2^1599) 0 := manyCut s h eq {639,898,1599} {1,3,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c648 : Cut (present s) (2^639 ||| 2^1021 ||| 2^1599) 0 := manyCut s h eq {639,1021,1599} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c649 : Cut (present s) (2^639 ||| 2^1024) 0 := pairCut s h eq 1024 639 71310401 (by decide +kernel)
include s h eq in
private theorem c650 : Cut (present s) (2^803 ||| 2^843 ||| 2^844) 0 := manyCut s h eq {803,843,844} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c651 : Cut (present s) (2^843 ||| 2^844 ||| 2^941) 0 := manyCut s h eq {843,844,941} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c652 : Cut (present s) (2^843 ||| 2^844 ||| 2^1034) 0 := manyCut s h eq {843,844,1034} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c653 : Cut (present s) (2^639 ||| 2^891 ||| 2^1661) 0 := manyCut s h eq {639,891,1661} {1,2,4} {0} 1 (by decide +kernel)
include s h eq in
private theorem c654 : Cut (present s) (2^844 ||| 2^891 ||| 2^1034) 0 := manyCut s h eq {844,891,1034} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c655 : Cut (present s) (2^689 ||| 2^803) 0 := pairCut s h eq 803 689 71309476 (by decide +kernel)
include s h eq in
private theorem c656 : Cut (present s) (2^689 ||| 2^833) 0 := pairCut s h eq 833 689 346299684 (by decide +kernel)
include s h eq in
private theorem c657 : Cut (present s) (2^689 ||| 2^845) 0 := pairCut s h eq 845 689 151001252 (by decide +kernel)
include s h eq in
private theorem c658 : Cut (present s) (2^689 ||| 2^851) 0 := pairCut s h eq 851 689 71308562 (by decide +kernel)
include s h eq in
private theorem c659 : Cut (present s) (2^689 ||| 2^857) 0 := pairCut s h eq 857 689 67378316 (by decide +kernel)
include s h eq in
private theorem c660 : Cut (present s) (2^689 ||| 2^893) 0 := pairCut s h eq 893 689 342105380 (by decide +kernel)
include s h eq in
private theorem c661 : Cut (present s) (2^689 ||| 2^941) 0 := pairCut s h eq 941 689 69213476 (by decide +kernel)
include s h eq in
private theorem c662 : Cut (present s) (2^689 ||| 2^1034) 0 := pairCut s h eq 1034 689 71309476 (by decide +kernel)
include s h eq in
private theorem c663 : Cut (present s) (2^593 ||| 2^1600) 0 := pairCut s h eq 593 1600 469834288 (by decide +kernel)
include s h eq in
private theorem c664 : Cut (present s) (2^1599 ||| 2^1600) 0 := pairCut s h eq 1599 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c665 : Cut (present s) (2^1600 ||| 2^1605) 0 := pairCut s h eq 1605 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c666 : Cut (present s) (2^1600 ||| 2^1653) 0 := pairCut s h eq 1653 1600 338957876 (by decide +kernel)
include s h eq in
private theorem c667 : Cut (present s) (2^790 ||| 2^1600) 0 := pairCut s h eq 790 1600 201333296 (by decide +kernel)
include s h eq in
private theorem c668 : Cut (present s) (2^808 ||| 2^1600) 0 := pairCut s h eq 808 1600 67377712 (by decide +kernel)
include s h eq in
private theorem c669 : Cut (present s) (2^832 ||| 2^1600) 0 := pairCut s h eq 832 1600 201333792 (by decide +kernel)
include s h eq in
private theorem c670 : Cut (present s) (2^1557 ||| 2^1559 ||| 2^1600) 0 := manyCut s h eq {1557,1559,1600} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c671 : Cut (present s) (2^1557 ||| 2^1577 ||| 2^1600) 0 := manyCut s h eq {1557,1577,1600} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c672 : Cut (present s) (2^1595 ||| 2^1600) 0 := pairCut s h eq 1595 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c673 : Cut (present s) (2^1600 ||| 2^1601) 0 := pairCut s h eq 1601 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c674 : Cut (present s) (2^1600 ||| 2^1607) 0 := pairCut s h eq 1607 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c675 : Cut (present s) (2^1600 ||| 2^1613) 0 := pairCut s h eq 1613 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c676 : Cut (present s) (2^1557 ||| 2^1600 ||| 2^1655) 0 := manyCut s h eq {1557,1600,1655} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c677 : Cut (present s) (2^939 ||| 2^1557) 0 := pairCut s h eq 939 1557 100668720 (by decide +kernel)
include s h eq in
private theorem c678 : Cut (present s) (2^1032 ||| 2^1557) 0 := pairCut s h eq 1032 1557 100668744 (by decide +kernel)
include s h eq in
private theorem c679 : Cut (present s) (2^591 ||| 2^1600) 0 := pairCut s h eq 591 1600 469834288 (by decide +kernel)
include s h eq in
private theorem c680 : Cut (present s) (2^940 ||| 2^1600) 0 := pairCut s h eq 940 1600 338959920 (by decide +kernel)
include s h eq in
private theorem c681 : Cut (present s) (2^447 ||| 2^833 ||| 2^1600) 0 := manyCut s h eq {447,833,1600} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c682 : Cut (present s) (2^636 ||| 2^833 ||| 2^1600) 0 := manyCut s h eq {636,833,1600} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c683 : Cut (present s) (2^639 ||| 2^833 ||| 2^1600) 0 := manyCut s h eq {639,833,1600} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c684 : Cut (present s) (2^845 ||| 2^1557 ||| 2^1655) 0 := manyCut s h eq {845,1557,1655} {1,2,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c685 : Cut (present s) (2^447 ||| 2^831 ||| 2^1600) 0 := manyCut s h eq {447,831,1600} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c686 : Cut (present s) (2^636 ||| 2^831 ||| 2^1600) 0 := manyCut s h eq {636,831,1600} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c687 : Cut (present s) (2^639 ||| 2^831 ||| 2^1600) 0 := manyCut s h eq {639,831,1600} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c688 : Cut (present s) (2^1033 ||| 2^1600) 0 := pairCut s h eq 1033 1600 100668490 (by decide +kernel)
include s h eq in
private theorem c689 : Cut (present s) (2^843 ||| 2^845 ||| 2^1655) 0 := manyCut s h eq {843,845,1655} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c690 : Cut (present s) (2^627 ||| 2^843 ||| 2^845) 0 := manyCut s h eq {627,843,845} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c691 : Cut (present s) (2^1600 ||| 2^1748) 0 := pairCut s h eq 1748 1600 167777354 (by decide +kernel)
include s h eq in
private theorem c692 : Cut (present s) (2^874 ||| 2^1790) 0 := pairCut s h eq 1790 874 354556194 (by decide +kernel)
include s h eq in
private theorem c693 : Cut (present s) (2^874 ||| 2^1793) 0 := pairCut s h eq 1793 874 474028322 (by decide +kernel)
include s h eq in
private theorem c694 : Cut (present s) (2^1600 ||| 2^1790) 0 := pairCut s h eq 1790 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c695 : Cut (present s) (2^1600 ||| 2^1793) 0 := pairCut s h eq 1793 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c696 : Cut (present s) (2^843 ||| 2^941 ||| 2^1557) 0 := manyCut s h eq {843,941,1557} {3,4,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c697 : Cut (present s) (2^447 ||| 2^898 ||| 2^1600) 0 := manyCut s h eq {447,898,1600} {1,3,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c698 : Cut (present s) (2^916 ||| 2^1600) 0 := pairCut s h eq 916 1600 338959408 (by decide +kernel)
include s h eq in
private theorem c699 : Cut (present s) (2^447 ||| 2^1021 ||| 2^1600) 0 := manyCut s h eq {447,1021,1600} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c700 : Cut (present s) (2^447 ||| 2^1024 ||| 2^1600) 0 := manyCut s h eq {447,1024,1600} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c701 : Cut (present s) (2^802 ||| 2^849) 0 := pairCut s h eq 849 802 16908546 (by decide +kernel)
include s h eq in
private theorem c702 : Cut (present s) (2^802 ||| 2^939) 0 := pairCut s h eq 939 802 83891252 (by decide +kernel)
include s h eq in
private theorem c703 : Cut (present s) (2^802 ||| 2^1571) 0 := pairCut s h eq 1571 802 271847476 (by decide +kernel)
include s h eq in
private theorem c704 : Cut (present s) (2^844 ||| 2^849) 0 := pairCut s h eq 849 844 83893314 (by decide +kernel)
include s h eq in
private theorem c705 : Cut (present s) (2^801 ||| 2^844 ||| 2^845) 0 := manyCut s h eq {801,844,845} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c706 : Cut (present s) (2^801 ||| 2^844 ||| 2^893) 0 := manyCut s h eq {801,844,893} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c707 : Cut (present s) (2^459 ||| 2^833 ||| 2^843 ||| 2^1600) 0 := manyCut s h eq {459,833,843,1600} {1,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c708 : Cut (present s) (2^639 ||| 2^898 ||| 2^1600) 0 := manyCut s h eq {639,898,1600} {1,3,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c709 : Cut (present s) (2^639 ||| 2^1021 ||| 2^1600) 0 := manyCut s h eq {639,1021,1600} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c710 : Cut (present s) (2^725 ||| 2^1581) 0 := pairCut s h eq 725 1581 138417328 (by decide +kernel)
include s h eq in
private theorem c711 : Cut (present s) (2^1571 ||| 2^1581) 0 := pairCut s h eq 1571 1581 34079240 (by decide +kernel)
include s h eq in
private theorem c712 : Cut (present s) (2^1577 ||| 2^1581) 0 := pairCut s h eq 1577 1581 786444 (by decide +kernel)
include s h eq in
private theorem c713 : Cut (present s) (2^1581 ||| 2^1583) 0 := pairCut s h eq 1583 1581 786444 (by decide +kernel)
include s h eq in
private theorem c714 : Cut (present s) (2^1581 ||| 2^1595) 0 := pairCut s h eq 1595 1581 336795724 (by decide +kernel)
include s h eq in
private theorem c715 : Cut (present s) (2^1581 ||| 2^1607) 0 := pairCut s h eq 1607 1581 303960606 (by decide +kernel)
include s h eq in
private theorem c716 : Cut (present s) (2^1581 ||| 2^1613) 0 := pairCut s h eq 1613 1581 34079240 (by decide +kernel)
include s h eq in
private theorem c717 : Cut (present s) (2^1581 ||| 2^1643) 0 := pairCut s h eq 1643 1581 167778380 (by decide +kernel)
include s h eq in
private theorem c718 : Cut (present s) (2^1581 ||| 2^1655) 0 := pairCut s h eq 1655 1581 305009198 (by decide +kernel)
include s h eq in
private theorem c719 : Cut (present s) (2^1581 ||| 2^1661) 0 := pairCut s h eq 1661 1581 34079240 (by decide +kernel)
include s h eq in
private theorem c720 : Cut (present s) (2^1581 ||| 2^1667) 0 := pairCut s h eq 1667 1581 34079240 (by decide +kernel)
include s h eq in
private theorem c721 : Cut (present s) (2^1581 ||| 2^1748) 0 := pairCut s h eq 1748 1581 307106382 (by decide +kernel)
include s h eq in
private theorem c722 : Cut (present s) (2^1581 ||| 2^1790) 0 := pairCut s h eq 1790 1581 100670028 (by decide +kernel)
include s h eq in
private theorem c723 : Cut (present s) (2^1581 ||| 2^1793) 0 := pairCut s h eq 1793 1581 340335180 (by decide +kernel)
include s h eq in
private theorem c724 : Cut (present s) (2^803 ||| 2^1641) 0 := pairCut s h eq 803 1641 339941936 (by decide +kernel)
include s h eq in
private theorem c725 : Cut (present s) (2^405 ||| 2^1641) 0 := pairCut s h eq 405 1641 201333296 (by decide +kernel)
include s h eq in
private theorem c726 : Cut (present s) (2^417 ||| 2^1641) 0 := pairCut s h eq 417 1641 201333296 (by decide +kernel)
include s h eq in
private theorem c727 : Cut (present s) (2^939 ||| 2^1641) 0 := pairCut s h eq 939 1641 69213744 (by decide +kernel)
include s h eq in
private theorem c728 : Cut (present s) (2^1032 ||| 2^1641) 0 := pairCut s h eq 1032 1641 100668744 (by decide +kernel)
include s h eq in
private theorem c729 : Cut (present s) (2^490 ||| 2^509 ||| 2^1021 ||| 2^1641) 0 := manyCut s h eq {490,509,1021,1641} {2,4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c730 : Cut (present s) (2^490 ||| 2^509 ||| 2^1024 ||| 2^1641) 0 := manyCut s h eq {490,509,1024,1641} {2,4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c731 : Cut (present s) (2^489 ||| 2^1641) 0 := pairCut s h eq 489 1641 201333776 (by decide +kernel)
include s h eq in
private theorem c732 : Cut (present s) (2^531 ||| 2^1641) 0 := pairCut s h eq 531 1641 338828336 (by decide +kernel)
include s h eq in
private theorem c733 : Cut (present s) (2^591 ||| 2^1641) 0 := pairCut s h eq 591 1641 469834288 (by decide +kernel)
include s h eq in
private theorem c734 : Cut (present s) (2^593 ||| 2^1654) 0 := pairCut s h eq 593 1654 470096432 (by decide +kernel)
include s h eq in
private theorem c735 : Cut (present s) (2^801 ||| 2^1654) 0 := pairCut s h eq 801 1654 339941428 (by decide +kernel)
include s h eq in
private theorem c736 : Cut (present s) (2^803 ||| 2^1654) 0 := pairCut s h eq 803 1654 339941428 (by decide +kernel)
include s h eq in
private theorem c737 : Cut (present s) (2^1569 ||| 2^1654) 0 := pairCut s h eq 1569 1654 100669492 (by decide +kernel)
include s h eq in
private theorem c738 : Cut (present s) (2^1581 ||| 2^1654) 0 := pairCut s h eq 1581 1654 305009198 (by decide +kernel)
include s h eq in
private theorem c739 : Cut (present s) (2^1599 ||| 2^1654) 0 := pairCut s h eq 1599 1654 100670004 (by decide +kernel)
include s h eq in
private theorem c740 : Cut (present s) (2^1605 ||| 2^1654) 0 := pairCut s h eq 1605 1654 271978550 (by decide +kernel)
include s h eq in
private theorem c741 : Cut (present s) (2^1641 ||| 2^1654) 0 := pairCut s h eq 1641 1654 35652128 (by decide +kernel)
include s h eq in
private theorem c742 : Cut (present s) (2^1653 ||| 2^1654) 0 := pairCut s h eq 1653 1654 2359332 (by decide +kernel)
include s h eq in
private theorem c743 : Cut (present s) (2^802 ||| 2^1654) 0 := pairCut s h eq 802 1654 339941428 (by decide +kernel)
include s h eq in
private theorem c744 : Cut (present s) (2^826 ||| 2^1654) 0 := pairCut s h eq 826 1654 67246628 (by decide +kernel)
include s h eq in
private theorem c745 : Cut (present s) (2^844 ||| 2^1654) 0 := pairCut s h eq 844 1654 505682468 (by decide +kernel)
include s h eq in
private theorem c746 : Cut (present s) (2^1571 ||| 2^1654) 0 := pairCut s h eq 1571 1654 167778356 (by decide +kernel)
include s h eq in
private theorem c747 : Cut (present s) (2^405 ||| 2^1654) 0 := pairCut s h eq 405 1654 336009776 (by decide +kernel)
include s h eq in
private theorem c748 : Cut (present s) (2^849 ||| 2^1654) 0 := pairCut s h eq 849 1654 67246628 (by decide +kernel)
include s h eq in
private theorem c749 : Cut (present s) (2^1032 ||| 2^1654) 0 := pairCut s h eq 1032 1654 338040136 (by decide +kernel)
include s h eq in
private theorem c750 : Cut (present s) (2^591 ||| 2^1654) 0 := pairCut s h eq 591 1654 470096432 (by decide +kernel)
include s h eq in
private theorem c751 : Cut (present s) (2^627 ||| 2^1654) 0 := pairCut s h eq 627 1654 335747620 (by decide +kernel)
include s h eq in
private theorem c752 : Cut (present s) (2^843 ||| 2^1557 ||| 2^1654) 0 := manyCut s h eq {843,1557,1654} {1,2,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c753 : Cut (present s) (2^845 ||| 2^1557 ||| 2^1654) 0 := manyCut s h eq {845,1557,1654} {1,2,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c754 : Cut (present s) (2^1557 ||| 2^1559 ||| 2^1654) 0 := manyCut s h eq {1557,1559,1654} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c755 : Cut (present s) (2^1557 ||| 2^1595 ||| 2^1654) 0 := manyCut s h eq {1557,1595,1654} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c756 : Cut (present s) (2^1601 ||| 2^1654) 0 := pairCut s h eq 1601 1654 372513332 (by decide +kernel)
include s h eq in
private theorem c757 : Cut (present s) (2^1607 ||| 2^1654) 0 := pairCut s h eq 1607 1654 271978550 (by decide +kernel)
include s h eq in
private theorem c758 : Cut (present s) (2^1649 ||| 2^1654) 0 := pairCut s h eq 1649 1654 2359332 (by decide +kernel)
include s h eq in
private theorem c759 : Cut (present s) (2^1654 ||| 2^1655) 0 := pairCut s h eq 1655 1654 2359332 (by decide +kernel)
include s h eq in
private theorem c760 : Cut (present s) (2^1654 ||| 2^1661) 0 := pairCut s h eq 1661 1654 35652128 (by decide +kernel)
include s h eq in
private theorem c761 : Cut (present s) (2^1654 ||| 2^1664) 0 := pairCut s h eq 1664 1654 35652128 (by decide +kernel)
include s h eq in
private theorem c762 : Cut (present s) (2^1654 ||| 2^1667) 0 := pairCut s h eq 1667 1654 35652128 (by decide +kernel)
include s h eq in
private theorem c763 : Cut (present s) (2^1557 ||| 2^1654 ||| 2^1748) 0 := manyCut s h eq {1557,1654,1748} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c764 : Cut (present s) (2^1654 ||| 2^1790) 0 := pairCut s h eq 1790 1654 100670004 (by decide +kernel)
include s h eq in
private theorem c765 : Cut (present s) (2^1654 ||| 2^1793) 0 := pairCut s h eq 1793 1654 100670004 (by decide +kernel)
include s h eq in
private theorem c766 : Cut (present s) (2^801 ||| 2^1613) 0 := pairCut s h eq 801 1613 470357314 (by decide +kernel)
include s h eq in
private theorem c767 : Cut (present s) (2^849 ||| 2^1613) 0 := pairCut s h eq 849 1613 404297026 (by decide +kernel)
include s h eq in
private theorem c768 : Cut (present s) (2^855 ||| 2^1613) 0 := pairCut s h eq 855 1613 404296996 (by decide +kernel)
include s h eq in
private theorem c769 : Cut (present s) (2^803 ||| 2^1613) 0 := pairCut s h eq 803 1613 201332034 (by decide +kernel)
include s h eq in
private theorem c770 : Cut (present s) (2^851 ||| 2^1613) 0 := pairCut s h eq 851 1613 404297026 (by decide +kernel)
include s h eq in
private theorem c771 : Cut (present s) (2^857 ||| 2^1613) 0 := pairCut s h eq 857 1613 404296996 (by decide +kernel)
include s h eq in
private theorem c772 : Cut (present s) (2^941 ||| 2^1613) 0 := pairCut s h eq 941 1613 372774180 (by decide +kernel)
include s h eq in
private theorem c773 : Cut (present s) (2^1034 ||| 2^1613) 0 := pairCut s h eq 1034 1613 374871362 (by decide +kernel)
include s h eq in
private theorem c774 : Cut (present s) (2^855 ||| 2^1746) 0 := pairCut s h eq 855 1746 67377730 (by decide +kernel)
include s h eq in
private theorem c775 : Cut (present s) (2^939 ||| 2^1746) 0 := pairCut s h eq 939 1746 100668720 (by decide +kernel)
include s h eq in
private theorem c776 : Cut (present s) (2^1032 ||| 2^1746) 0 := pairCut s h eq 1032 1746 71310658 (by decide +kernel)
include s h eq in
private theorem c777 : Cut (present s) (2^895 ||| 2^1654) 0 := pairCut s h eq 895 1654 338040102 (by decide +kernel)
include s h eq in
private theorem c778 : Cut (present s) (2^490 ||| 2^898 ||| 2^1654) 0 := manyCut s h eq {490,898,1654} {1,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c779 : Cut (present s) (2^916 ||| 2^1654) 0 := pairCut s h eq 916 1654 69213232 (by decide +kernel)
include s h eq in
private theorem c780 : Cut (present s) (2^940 ||| 2^1654) 0 := pairCut s h eq 940 1654 69213732 (by decide +kernel)
include s h eq in
private theorem c781 : Cut (present s) (2^1643 ||| 2^1654) 0 := pairCut s h eq 1643 1654 35652128 (by decide +kernel)
include s h eq in
private theorem c782 : Cut (present s) (2^508 ||| 2^509) 0 := pairCut s h eq 509 508 8913032 (by decide +kernel)
include s h eq in
private theorem c783 : Cut (present s) (2^508 ||| 2^801) 0 := pairCut s h eq 801 508 470357314 (by decide +kernel)
include s h eq in
private theorem c784 : Cut (present s) (2^508 ||| 2^803) 0 := pairCut s h eq 803 508 470357314 (by decide +kernel)
include s h eq in
private theorem c785 : Cut (present s) (2^508 ||| 2^851) 0 := pairCut s h eq 851 508 75502674 (by decide +kernel)
include s h eq in
private theorem c786 : Cut (present s) (2^508 ||| 2^1582) 0 := pairCut s h eq 1582 508 67640460 (by decide +kernel)
include s h eq in
private theorem c787 : Cut (present s) (2^508 ||| 2^1606) 0 := pairCut s h eq 1606 508 75503122 (by decide +kernel)
include s h eq in
private theorem c788 : Cut (present s) (2^508 ||| 2^1642) 0 := pairCut s h eq 1642 508 201332876 (by decide +kernel)
include s h eq in
private theorem c789 : Cut (present s) (2^508 ||| 2^808) 0 := pairCut s h eq 808 508 336403468 (by decide +kernel)
include s h eq in
private theorem c790 : Cut (present s) (2^417 ||| 2^508) 0 := pairCut s h eq 417 508 8913032 (by decide +kernel)
include s h eq in
private theorem c791 : Cut (present s) (2^459 ||| 2^508) 0 := pairCut s h eq 459 508 8913032 (by decide +kernel)
include s h eq in
private theorem c792 : Cut (present s) (2^507 ||| 2^508) 0 := pairCut s h eq 507 508 8913032 (by decide +kernel)
include s h eq in
private theorem c793 : Cut (present s) (2^508 ||| 2^513) 0 := pairCut s h eq 513 508 8913032 (by decide +kernel)
include s h eq in
private theorem c794 : Cut (present s) (2^491 ||| 2^851) 0 := pairCut s h eq 851 491 67247250 (by decide +kernel)
include s h eq in
private theorem c795 : Cut (present s) (2^491 ||| 2^857) 0 := pairCut s h eq 857 491 75502860 (by decide +kernel)
include s h eq in
private theorem c796 : Cut (present s) (2^491 ||| 2^893) 0 := pairCut s h eq 893 491 201332882 (by decide +kernel)
include s h eq in
private theorem c797 : Cut (present s) (2^491 ||| 2^1569) 0 := pairCut s h eq 1569 491 469964360 (by decide +kernel)
include s h eq in
private theorem c798 : Cut (present s) (2^491 ||| 2^1570) 0 := pairCut s h eq 1570 491 469964360 (by decide +kernel)
include s h eq in
private theorem c799 : Cut (present s) (2^491 ||| 2^1582) 0 := pairCut s h eq 1582 491 75502668 (by decide +kernel)
include s h eq in
private theorem c800 : Cut (present s) (2^491 ||| 2^1583) 0 := pairCut s h eq 1583 491 75502668 (by decide +kernel)
include s h eq in
private theorem c801 : Cut (present s) (2^491 ||| 2^1595) 0 := pairCut s h eq 1595 491 336796690 (by decide +kernel)
include s h eq in
private theorem c802 : Cut (present s) (2^405 ||| 2^491) 0 := pairCut s h eq 405 491 8519810 (by decide +kernel)
include s h eq in
private theorem c803 : Cut (present s) (2^417 ||| 2^491) 0 := pairCut s h eq 417 491 8519810 (by decide +kernel)
include s h eq in
private theorem c804 : Cut (present s) (2^489 ||| 2^491) 0 := pairCut s h eq 489 491 8519810 (by decide +kernel)
include s h eq in
private theorem c805 : Cut (present s) (2^491 ||| 2^495 ||| 2^508) 0 := manyCut s h eq {491,495,508} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c806 : Cut (present s) (2^491 ||| 2^513) 0 := pairCut s h eq 513 491 8519810 (by decide +kernel)
include s h eq in
private theorem c807 : Cut (present s) (2^491 ||| 2^508 ||| 2^531) 0 := manyCut s h eq {491,508,531} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c808 : Cut (present s) (2^826 ||| 2^833 ||| 2^843) 0 := manyCut s h eq {826,833,843} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c809 : Cut (present s) (2^508 ||| 2^874) 0 := pairCut s h eq 874 508 201332876 (by decide +kernel)
include s h eq in
private theorem c810 : Cut (present s) (2^508 ||| 2^892) 0 := pairCut s h eq 892 508 201333764 (by decide +kernel)
include s h eq in
private theorem c811 : Cut (present s) (2^508 ||| 2^916) 0 := pairCut s h eq 916 508 69212300 (by decide +kernel)
include s h eq in
private theorem c812 : Cut (present s) (2^802 ||| 2^1569) 0 := pairCut s h eq 1569 802 271847476 (by decide +kernel)
include s h eq in
private theorem c813 : Cut (present s) (2^802 ||| 2^1570) 0 := pairCut s h eq 1570 802 271847476 (by decide +kernel)
include s h eq in
private theorem c814 : Cut (present s) (2^491 ||| 2^1607) 0 := pairCut s h eq 1607 491 338828434 (by decide +kernel)
include s h eq in
private theorem c815 : Cut (present s) (2^491 ||| 2^1643) 0 := pairCut s h eq 1643 491 201333776 (by decide +kernel)
include s h eq in
private theorem c816 : Cut (present s) (2^491 ||| 2^1661) 0 := pairCut s h eq 1661 491 201332882 (by decide +kernel)
include s h eq in
private theorem c817 : Cut (present s) (2^491 ||| 2^508 ||| 2^802 ||| 2^1667) 0 := manyCut s h eq {491,508,802,1667} {0,1,3,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c818 : Cut (present s) (2^491 ||| 2^508 ||| 2^802 ||| 2^1793) 0 := manyCut s h eq {491,508,802,1793} {2,4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c819 : Cut (present s) (2^417 ||| 2^802) 0 := pairCut s h eq 417 802 271847476 (by decide +kernel)
include s h eq in
private theorem c820 : Cut (present s) (2^802 ||| 2^1642) 0 := pairCut s h eq 1642 802 407049776 (by decide +kernel)
include s h eq in
private theorem c821 : Cut (present s) (2^1599 ||| 2^1747) 0 := pairCut s h eq 1747 1599 100668490 (by decide +kernel)
include s h eq in
private theorem c822 : Cut (present s) (2^895 ||| 2^1569) 0 := pairCut s h eq 1569 895 474616897 (by decide +kernel)
include s h eq in
private theorem c823 : Cut (present s) (2^491 ||| 2^895 ||| 2^1641) 0 := manyCut s h eq {491,895,1641} {1,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c824 : Cut (present s) (2^895 ||| 2^1570) 0 := pairCut s h eq 1570 895 201331777 (by decide +kernel)
include s h eq in
private theorem c825 : Cut (present s) (2^508 ||| 2^1559 ||| 2^1605) 0 := manyCut s h eq {508,1559,1605} {1,2,4} {2} 1 (by decide +kernel)
include s h eq in
private theorem c826 : Cut (present s) (2^1557 ||| 2^1582) 0 := pairCut s h eq 1582 1557 100670536 (by decide +kernel)
include s h eq in
private theorem c827 : Cut (present s) (2^1557 ||| 2^1559 ||| 2^1747) 0 := manyCut s h eq {1557,1559,1747} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c828 : Cut (present s) (2^491 ||| 2^898 ||| 2^1641) 0 := manyCut s h eq {491,898,1641} {1,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c829 : Cut (present s) (2^898 ||| 2^1570) 0 := pairCut s h eq 1570 898 336272448 (by decide +kernel)
include s h eq in
private theorem c830 : Cut (present s) (2^491 ||| 2^898 ||| 2^1654) 0 := manyCut s h eq {491,898,1654} {1,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c831 : Cut (present s) (2^898 ||| 2^1667) 0 := pairCut s h eq 1667 898 271257643 (by decide +kernel)
include s h eq in
private theorem c832 : Cut (present s) (2^491 ||| 2^508 ||| 2^898 ||| 2^1793) 0 := manyCut s h eq {491,508,898,1793} {2,4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c833 : Cut (present s) (2^790 ||| 2^849) 0 := pairCut s h eq 790 849 16908546 (by decide +kernel)
include s h eq in
private theorem c834 : Cut (present s) (2^808 ||| 2^849) 0 := pairCut s h eq 808 849 336402514 (by decide +kernel)
include s h eq in
private theorem c835 : Cut (present s) (2^826 ||| 2^849) 0 := pairCut s h eq 826 849 1179666 (by decide +kernel)
include s h eq in
private theorem c836 : Cut (present s) (2^849 ||| 2^850) 0 := pairCut s h eq 850 849 1179666 (by decide +kernel)
include s h eq in
private theorem c837 : Cut (present s) (2^849 ||| 2^856) 0 := pairCut s h eq 856 849 287183134 (by decide +kernel)
include s h eq in
private theorem c838 : Cut (present s) (2^849 ||| 2^874) 0 := pairCut s h eq 874 849 16908546 (by decide +kernel)
include s h eq in
private theorem c839 : Cut (present s) (2^849 ||| 2^892) 0 := pairCut s h eq 892 849 151001170 (by decide +kernel)
include s h eq in
private theorem c840 : Cut (present s) (2^849 ||| 2^895) 0 := pairCut s h eq 895 849 16908546 (by decide +kernel)
include s h eq in
private theorem c841 : Cut (present s) (2^849 ||| 2^898) 0 := pairCut s h eq 898 849 16908546 (by decide +kernel)
include s h eq in
private theorem c842 : Cut (present s) (2^849 ||| 2^940) 0 := pairCut s h eq 940 849 289018170 (by decide +kernel)
include s h eq in
private theorem c843 : Cut (present s) (2^849 ||| 2^1021) 0 := pairCut s h eq 1021 849 83892562 (by decide +kernel)
include s h eq in
private theorem c844 : Cut (present s) (2^849 ||| 2^1024) 0 := pairCut s h eq 1024 849 339941714 (by decide +kernel)
include s h eq in
private theorem c845 : Cut (present s) (2^849 ||| 2^1033) 0 := pairCut s h eq 1033 849 291115354 (by decide +kernel)
include s h eq in
private theorem c846 : Cut (present s) (2^891 ||| 2^1570) 0 := pairCut s h eq 1570 891 340334884 (by decide +kernel)
include s h eq in
private theorem c847 : Cut (present s) (2^508 ||| 2^891 ||| 2^1577) 0 := manyCut s h eq {508,891,1577} {1,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c848 : Cut (present s) (2^508 ||| 2^891 ||| 2^1664) 0 := manyCut s h eq {508,891,1664} {3,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c849 : Cut (present s) (2^508 ||| 2^891 ||| 2^1667) 0 := manyCut s h eq {508,891,1667} {3,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c850 : Cut (present s) (2^491 ||| 2^508 ||| 2^891 ||| 2^1790) 0 := manyCut s h eq {491,508,891,1790} {2,4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c851 : Cut (present s) (2^491 ||| 2^508 ||| 2^891 ||| 2^1793) 0 := manyCut s h eq {491,508,891,1793} {2,4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c852 : Cut (present s) (2^491 ||| 2^845 ||| 2^855) 0 := manyCut s h eq {491,845,855} {2,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c853 : Cut (present s) (2^508 ||| 2^1558 ||| 2^1605) 0 := manyCut s h eq {508,1558,1605} {1,2,4} {2} 1 (by decide +kernel)
include s h eq in
private theorem c854 : Cut (present s) (2^826 ||| 2^831 ||| 2^845) 0 := manyCut s h eq {826,831,845} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c855 : Cut (present s) (2^491 ||| 2^802 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {491,802,1557,1558} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c856 : Cut (present s) (2^491 ||| 2^898 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {491,898,1557,1558} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c857 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1577) 0 := manyCut s h eq {1557,1558,1577} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c858 : Cut (present s) (2^491 ||| 2^508 ||| 2^675) 0 := manyCut s h eq {491,508,675} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c859 : Cut (present s) (2^491 ||| 2^678) 0 := pairCut s h eq 678 491 8519810 (by decide +kernel)
include s h eq in
private theorem c860 : Cut (present s) (2^491 ||| 2^696) 0 := pairCut s h eq 696 491 142611468 (by decide +kernel)
include s h eq in
private theorem c861 : Cut (present s) (2^491 ||| 2^508 ||| 2^723) 0 := manyCut s h eq {491,508,723} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c862 : Cut (present s) (2^826 ||| 2^843 ||| 2^845) 0 := manyCut s h eq {826,843,845} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c863 : Cut (present s) (2^508 ||| 2^856) 0 := pairCut s h eq 856 508 338435212 (by decide +kernel)
include s h eq in
private theorem c864 : Cut (present s) (2^491 ||| 2^790 ||| 2^1558 ||| 2^1571) 0 := manyCut s h eq {491,790,1558,1571} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c865 : Cut (present s) (2^508 ||| 2^843 ||| 2^845 ||| 2^1577) 0 := manyCut s h eq {508,843,845,1577} {0,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c866 : Cut (present s) (2^1558 ||| 2^1577 ||| 2^1599) 0 := manyCut s h eq {1558,1577,1599} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c867 : Cut (present s) (2^491 ||| 2^790 ||| 2^1558 ||| 2^1667) 0 := manyCut s h eq {491,790,1558,1667} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c868 : Cut (present s) (2^447 ||| 2^491 ||| 2^790 ||| 2^1558 ||| 2^1599) 0 := manyCut s h eq {447,491,790,1558,1599} {3,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c869 : Cut (present s) (2^491 ||| 2^508 ||| 2^687) 0 := manyCut s h eq {491,508,687} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c870 : Cut (present s) (2^491 ||| 2^508 ||| 2^845 ||| 2^891 ||| 2^1641) 0 := manyCut s h eq {491,508,845,891,1641} {1,2,4,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c871 : Cut (present s) (2^508 ||| 2^832 ||| 2^845 ||| 2^891 ||| 2^1599) 0 := manyCut s h eq {508,832,845,891,1599} {1,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c872 : Cut (present s) (2^1032 ||| 2^1600) 0 := pairCut s h eq 1032 1600 100668490 (by decide +kernel)
include s h eq in
private theorem c873 : Cut (present s) (2^939 ||| 2^1581) 0 := pairCut s h eq 939 1581 100668720 (by decide +kernel)
include s h eq in
private theorem c874 : Cut (present s) (2^491 ||| 2^855 ||| 2^1641) 0 := manyCut s h eq {491,855,1641} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c875 : Cut (present s) (2^491 ||| 2^826 ||| 2^1641) 0 := manyCut s h eq {491,826,1641} {2,3,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c876 : Cut (present s) (2^491 ||| 2^508 ||| 2^1021 ||| 2^1641) 0 := manyCut s h eq {491,508,1021,1641} {2,4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c877 : Cut (present s) (2^491 ||| 2^508 ||| 2^1024 ||| 2^1641) 0 := manyCut s h eq {491,508,1024,1641} {2,4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c878 : Cut (present s) (2^843 ||| 2^845 ||| 2^1654) 0 := manyCut s h eq {843,845,1654} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c879 : Cut (present s) (2^855 ||| 2^1747) 0 := pairCut s h eq 855 1747 67377730 (by decide +kernel)
include s h eq in
private theorem c880 : Cut (present s) (2^939 ||| 2^1747) 0 := pairCut s h eq 939 1747 100668720 (by decide +kernel)
include s h eq in
private theorem c881 : Cut (present s) (2^508 ||| 2^845 ||| 2^1557 ||| 2^1747) 0 := manyCut s h eq {508,845,1557,1747} {1,2,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c882 : Cut (present s) (2^1569 ||| 2^1747) 0 := pairCut s h eq 1569 1747 71309898 (by decide +kernel)
include s h eq in
private theorem c883 : Cut (present s) (2^1581 ||| 2^1747) 0 := pairCut s h eq 1581 1747 307106382 (by decide +kernel)
include s h eq in
private theorem c884 : Cut (present s) (2^508 ||| 2^1605 ||| 2^1747) 0 := manyCut s h eq {508,1605,1747} {1,2,4} {2} 1 (by decide +kernel)
include s h eq in
private theorem c885 : Cut (present s) (2^845 ||| 2^1653) 0 := pairCut s h eq 1653 845 83891748 (by decide +kernel)
include s h eq in
private theorem c886 : Cut (present s) (2^508 ||| 2^845 ||| 2^1559 ||| 2^1747) 0 := manyCut s h eq {508,845,1559,1747} {1,2,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c887 : Cut (present s) (2^1571 ||| 2^1747) 0 := pairCut s h eq 1571 1747 71309898 (by decide +kernel)
include s h eq in
private theorem c888 : Cut (present s) (2^1577 ||| 2^1747) 0 := pairCut s h eq 1577 1747 340530185 (by decide +kernel)
include s h eq in
private theorem c889 : Cut (present s) (2^1583 ||| 2^1747) 0 := pairCut s h eq 1583 1747 307106382 (by decide +kernel)
include s h eq in
private theorem c890 : Cut (present s) (2^1601 ||| 2^1747) 0 := pairCut s h eq 1601 1747 167778378 (by decide +kernel)
include s h eq in
private theorem c891 : Cut (present s) (2^508 ||| 2^845 ||| 2^1613 ||| 2^1747) 0 := manyCut s h eq {508,845,1613,1747} {1,2,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c892 : Cut (present s) (2^1649 ||| 2^1747) 0 := pairCut s h eq 1649 1747 371464266 (by decide +kernel)
include s h eq in
private theorem c893 : Cut (present s) (2^845 ||| 2^1655 ||| 2^1747) 0 := manyCut s h eq {845,1655,1747} {1,2,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c894 : Cut (present s) (2^1664 ||| 2^1747) 0 := pairCut s h eq 1664 1747 100670026 (by decide +kernel)
include s h eq in
private theorem c895 : Cut (present s) (2^1667 ||| 2^1747) 0 := pairCut s h eq 1667 1747 71309898 (by decide +kernel)
include s h eq in
private theorem c896 : Cut (present s) (2^1747 ||| 2^1748) 0 := pairCut s h eq 1748 1747 4325442 (by decide +kernel)
include s h eq in
private theorem c897 : Cut (present s) (2^1747 ||| 2^1790) 0 := pairCut s h eq 1790 1747 37749312 (by decide +kernel)
include s h eq in
private theorem c898 : Cut (present s) (2^1747 ||| 2^1793) 0 := pairCut s h eq 1793 1747 37749312 (by decide +kernel)
include s h eq in
private theorem c899 : Cut (present s) (2^941 ||| 2^1569) 0 := pairCut s h eq 1569 941 340334644 (by decide +kernel)
include s h eq in
private theorem c900 : Cut (present s) (2^941 ||| 2^1581) 0 := pairCut s h eq 1581 941 67639600 (by decide +kernel)
include s h eq in
private theorem c901 : Cut (present s) (2^941 ||| 2^1570) 0 := pairCut s h eq 1570 941 340334644 (by decide +kernel)
include s h eq in
private theorem c902 : Cut (present s) (2^941 ||| 2^1582) 0 := pairCut s h eq 1582 941 67639600 (by decide +kernel)
include s h eq in
private theorem c903 : Cut (present s) (2^941 ||| 2^1559) 0 := pairCut s h eq 1559 941 489691440 (by decide +kernel)
include s h eq in
private theorem c904 : Cut (present s) (2^941 ||| 2^1571) 0 := pairCut s h eq 1571 941 340334644 (by decide +kernel)
include s h eq in
private theorem c905 : Cut (present s) (2^941 ||| 2^1577) 0 := pairCut s h eq 1577 941 67639600 (by decide +kernel)
include s h eq in
private theorem c906 : Cut (present s) (2^941 ||| 2^1655) 0 := pairCut s h eq 1655 941 69213476 (by decide +kernel)
include s h eq in
private theorem c907 : Cut (present s) (2^941 ||| 2^1664) 0 := pairCut s h eq 1664 941 339220024 (by decide +kernel)
include s h eq in
private theorem c908 : Cut (present s) (2^508 ||| 2^941 ||| 2^1667) 0 := manyCut s h eq {508,941,1667} {3,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c909 : Cut (present s) (2^941 ||| 2^1748) 0 := pairCut s h eq 1748 941 339220784 (by decide +kernel)
include s h eq in
private theorem c910 : Cut (present s) (2^591 ||| 2^941) 0 := pairCut s h eq 591 941 336140592 (by decide +kernel)
include s h eq in
private theorem c911 : Cut (present s) (2^627 ||| 2^941) 0 := pairCut s h eq 627 941 470882596 (by decide +kernel)
include s h eq in
private theorem c912 : Cut (present s) (2^941 ||| 2^1747) 0 := pairCut s h eq 1747 941 339220034 (by decide +kernel)
include s h eq in
private theorem c913 : Cut (present s) (2^826 ||| 2^843 ||| 2^941) 0 := manyCut s h eq {826,843,941} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c914 : Cut (present s) (2^832 ||| 2^941) 0 := pairCut s h eq 832 941 355735860 (by decide +kernel)
include s h eq in
private theorem c915 : Cut (present s) (2^856 ||| 2^941) 0 := pairCut s h eq 856 941 272371772 (by decide +kernel)
include s h eq in
private theorem c916 : Cut (present s) (2^874 ||| 2^941) 0 := pairCut s h eq 874 941 18874656 (by decide +kernel)
include s h eq in
private theorem c917 : Cut (present s) (2^892 ||| 2^941) 0 := pairCut s h eq 892 941 18874656 (by decide +kernel)
include s h eq in
private theorem c918 : Cut (present s) (2^895 ||| 2^941) 0 := pairCut s h eq 895 941 18874656 (by decide +kernel)
include s h eq in
private theorem c919 : Cut (present s) (2^898 ||| 2^941) 0 := pairCut s h eq 898 941 18874656 (by decide +kernel)
include s h eq in
private theorem c920 : Cut (present s) (2^940 ||| 2^941) 0 := pairCut s h eq 940 941 3145776 (by decide +kernel)
include s h eq in
private theorem c921 : Cut (present s) (2^941 ||| 2^1021) 0 := pairCut s h eq 1021 941 83892532 (by decide +kernel)
include s h eq in
private theorem c922 : Cut (present s) (2^941 ||| 2^1024) 0 := pairCut s h eq 1024 941 83892532 (by decide +kernel)
include s h eq in
private theorem c923 : Cut (present s) (2^843 ||| 2^941 ||| 2^1033) 0 := manyCut s h eq {843,941,1033} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c924 : Cut (present s) (2^790 ||| 2^1570) 0 := pairCut s h eq 1570 790 201332296 (by decide +kernel)
include s h eq in
private theorem c925 : Cut (present s) (2^790 ||| 2^1582) 0 := pairCut s h eq 1582 790 403117640 (by decide +kernel)
include s h eq in
private theorem c926 : Cut (present s) (2^790 ||| 2^1642) 0 := pairCut s h eq 1642 790 201332272 (by decide +kernel)
include s h eq in
private theorem c927 : Cut (present s) (2^1032 ||| 2^1569) 0 := pairCut s h eq 1569 1032 71310920 (by decide +kernel)
include s h eq in
private theorem c928 : Cut (present s) (2^1032 ||| 2^1599) 0 := pairCut s h eq 1599 1032 167778378 (by decide +kernel)
include s h eq in
private theorem c929 : Cut (present s) (2^1032 ||| 2^1605) 0 := pairCut s h eq 1605 1032 68163912 (by decide +kernel)
include s h eq in
private theorem c930 : Cut (present s) (2^1032 ||| 2^1653) 0 := pairCut s h eq 1653 1032 83891748 (by decide +kernel)
include s h eq in
private theorem c931 : Cut (present s) (2^849 ||| 2^1034) 0 := pairCut s h eq 849 1034 291115354 (by decide +kernel)
include s h eq in
private theorem c932 : Cut (present s) (2^491 ||| 2^855 ||| 2^1034) 0 := manyCut s h eq {491,855,1034} {2,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c933 : Cut (present s) (2^1032 ||| 2^1034) 0 := pairCut s h eq 1032 1034 4718664 (by decide +kernel)
include s h eq in
private theorem c934 : Cut (present s) (2^1034 ||| 2^1654) 0 := pairCut s h eq 1654 1034 405149220 (by decide +kernel)
include s h eq in
private theorem c935 : Cut (present s) (2^826 ||| 2^1034) 0 := pairCut s h eq 826 1034 340923395 (by decide +kernel)
include s h eq in
private theorem c936 : Cut (present s) (2^832 ||| 2^1034) 0 := pairCut s h eq 832 1034 151001162 (by decide +kernel)
include s h eq in
private theorem c937 : Cut (present s) (2^850 ||| 2^1034) 0 := pairCut s h eq 850 1034 291115354 (by decide +kernel)
include s h eq in
private theorem c938 : Cut (present s) (2^895 ||| 2^1034) 0 := pairCut s h eq 895 1034 83892554 (by decide +kernel)
include s h eq in
private theorem c939 : Cut (present s) (2^898 ||| 2^1034) 0 := pairCut s h eq 898 1034 71309642 (by decide +kernel)
include s h eq in
private theorem c940 : Cut (present s) (2^916 ||| 2^1034) 0 := pairCut s h eq 916 1034 355473482 (by decide +kernel)
include s h eq in
private theorem c941 : Cut (present s) (2^1034 ||| 2^1559) 0 := pairCut s h eq 1559 1034 491264328 (by decide +kernel)
include s h eq in
private theorem c942 : Cut (present s) (2^1034 ||| 2^1577) 0 := pairCut s h eq 1577 1034 67639618 (by decide +kernel)
include s h eq in
private theorem c943 : Cut (present s) (2^491 ||| 2^1649) 0 := pairCut s h eq 1649 491 69212306 (by decide +kernel)
include s h eq in
private theorem c944 : Cut (present s) (2^1034 ||| 2^1655) 0 := pairCut s h eq 1655 1034 83892552 (by decide +kernel)
include s h eq in
private theorem c945 : Cut (present s) (2^405 ||| 2^1034) 0 := pairCut s h eq 405 1034 411440262 (by decide +kernel)
include s h eq in
private theorem c946 : Cut (present s) (2^627 ||| 2^1034) 0 := pairCut s h eq 627 1034 138417155 (by decide +kernel)
include s h eq in
private theorem c947 : Cut (present s) (2^491 ||| 2^843 ||| 2^1034 ||| 2^1557) 0 := manyCut s h eq {491,843,1034,1557} {3,4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c948 : Cut (present s) (2^1034 ||| 2^1605) 0 := pairCut s h eq 1605 1034 68163912 (by decide +kernel)
include s h eq in
private theorem c949 : Cut (present s) (2^491 ||| 2^843 ||| 2^1034 ||| 2^1558) 0 := manyCut s h eq {491,843,1034,1558} {3,4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c950 : Cut (present s) (2^843 ||| 2^940 ||| 2^1034) 0 := manyCut s h eq {843,940,1034} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c951 : Cut (present s) (2^1021 ||| 2^1034) 0 := pairCut s h eq 1021 1034 20971840 (by decide +kernel)
include s h eq in
private theorem c952 : Cut (present s) (2^1024 ||| 2^1034) 0 := pairCut s h eq 1024 1034 20971840 (by decide +kernel)
include s h eq in
private theorem c953 : Cut (present s) (2^1033 ||| 2^1034) 0 := pairCut s h eq 1033 1034 4718664 (by decide +kernel)
include s h eq in
private theorem c954 : Cut (present s) (2^491 ||| 2^790 ||| 2^1034 ||| 2^1558) 0 := manyCut s h eq {491,790,1034,1558} {3,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c955 : Cut (present s) (2^939 ||| 2^1569) 0 := pairCut s h eq 1569 939 340334644 (by decide +kernel)
include s h eq in
private theorem c956 : Cut (present s) (2^939 ||| 2^1599) 0 := pairCut s h eq 1599 939 339222064 (by decide +kernel)
include s h eq in
private theorem c957 : Cut (present s) (2^939 ||| 2^1605) 0 := pairCut s h eq 1605 939 68165168 (by decide +kernel)
include s h eq in
private theorem c958 : Cut (present s) (2^939 ||| 2^1653) 0 := pairCut s h eq 1653 939 69213476 (by decide +kernel)
include s h eq in
private theorem c959 : Cut (present s) (2^593 ||| 2^1606) 0 := pairCut s h eq 1606 593 75502642 (by decide +kernel)
include s h eq in
private theorem c960 : Cut (present s) (2^593 ||| 2^1642) 0 := pairCut s h eq 1642 593 474027568 (by decide +kernel)
include s h eq in
private theorem c961 : Cut (present s) (2^593 ||| 2^1747) 0 := pairCut s h eq 1747 593 71309321 (by decide +kernel)
include s h eq in
private theorem c962 : Cut (present s) (2^405 ||| 2^593) 0 := pairCut s h eq 405 593 8650884 (by decide +kernel)
include s h eq in
private theorem c963 : Cut (present s) (2^447 ||| 2^593) 0 := pairCut s h eq 447 593 8650884 (by decide +kernel)
include s h eq in
private theorem c964 : Cut (present s) (2^495 ||| 2^593) 0 := pairCut s h eq 495 593 8650884 (by decide +kernel)
include s h eq in
private theorem c965 : Cut (present s) (2^531 ||| 2^593) 0 := pairCut s h eq 531 593 142611504 (by decide +kernel)
include s h eq in
private theorem c966 : Cut (present s) (2^591 ||| 2^593) 0 := pairCut s h eq 591 593 271716402 (by decide +kernel)
include s h eq in
private theorem c967 : Cut (present s) (2^593 ||| 2^627) 0 := pairCut s h eq 627 593 339811329 (by decide +kernel)
include s h eq in
private theorem c968 : Cut (present s) (2^593 ||| 2^636) 0 := pairCut s h eq 636 593 8650884 (by decide +kernel)
include s h eq in
private theorem c969 : Cut (present s) (2^593 ||| 2^639) 0 := pairCut s h eq 639 593 8650884 (by decide +kernel)
include s h eq in
private theorem c970 : Cut (present s) (2^593 ||| 2^675) 0 := pairCut s h eq 675 593 339811329 (by decide +kernel)
include s h eq in
private theorem c971 : Cut (present s) (2^593 ||| 2^678) 0 := pairCut s h eq 678 593 142611474 (by decide +kernel)
include s h eq in
private theorem c972 : Cut (present s) (2^593 ||| 2^687) 0 := pairCut s h eq 687 593 8650884 (by decide +kernel)
include s h eq in
private theorem c973 : Cut (present s) (2^508 ||| 2^696) 0 := pairCut s h eq 696 508 8913032 (by decide +kernel)
include s h eq in
private theorem c974 : Cut (present s) (2^593 ||| 2^723) 0 := pairCut s h eq 723 593 406918194 (by decide +kernel)
include s h eq in
private theorem c975 : Cut (present s) (2^489 ||| 2^1569) 0 := pairCut s h eq 1569 489 201332296 (by decide +kernel)
include s h eq in
private theorem c976 : Cut (present s) (2^489 ||| 2^1581) 0 := pairCut s h eq 1581 489 201331788 (by decide +kernel)
include s h eq in
private theorem c977 : Cut (present s) (2^489 ||| 2^1570) 0 := pairCut s h eq 1570 489 469964360 (by decide +kernel)
include s h eq in
private theorem c978 : Cut (present s) (2^508 ||| 2^677 ||| 2^891) 0 := manyCut s h eq {508,677,891} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c979 : Cut (present s) (2^508 ||| 2^677 ||| 2^893) 0 := manyCut s h eq {508,677,893} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c980 : Cut (present s) (2^508 ||| 2^677 ||| 2^1605) 0 := manyCut s h eq {508,677,1605} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c981 : Cut (present s) (2^677 ||| 2^1582) 0 := pairCut s h eq 1582 677 71308812 (by decide +kernel)
include s h eq in
private theorem c982 : Cut (present s) (2^677 ||| 2^1606) 0 := pairCut s h eq 1606 677 75503122 (by decide +kernel)
include s h eq in
private theorem c983 : Cut (present s) (2^508 ||| 2^850) 0 := pairCut s h eq 850 508 75502674 (by decide +kernel)
include s h eq in
private theorem c984 : Cut (present s) (2^489 ||| 2^508 ||| 2^677) 0 := manyCut s h eq {489,508,677} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c985 : Cut (present s) (2^495 ||| 2^508 ||| 2^677) 0 := manyCut s h eq {495,508,677} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c986 : Cut (present s) (2^508 ||| 2^531 ||| 2^677) 0 := manyCut s h eq {508,531,677} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c987 : Cut (present s) (2^405 ||| 2^1569) 0 := pairCut s h eq 1569 405 201332296 (by decide +kernel)
include s h eq in
private theorem c988 : Cut (present s) (2^405 ||| 2^1581) 0 := pairCut s h eq 1581 405 344856136 (by decide +kernel)
include s h eq in
private theorem c989 : Cut (present s) (2^405 ||| 2^1605) 0 := pairCut s h eq 1605 405 345380400 (by decide +kernel)
include s h eq in
private theorem c990 : Cut (present s) (2^405 ||| 2^1653) 0 := pairCut s h eq 1653 405 403117616 (by decide +kernel)
include s h eq in
private theorem c991 : Cut (present s) (2^405 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {405,1557,1558} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c992 : Cut (present s) (2^405 ||| 2^1570) 0 := pairCut s h eq 1570 405 469964360 (by decide +kernel)
include s h eq in
private theorem c993 : Cut (present s) (2^405 ||| 2^1642) 0 := pairCut s h eq 1642 405 469964336 (by decide +kernel)
include s h eq in
private theorem c994 : Cut (present s) (2^405 ||| 2^1747) 0 := pairCut s h eq 1747 405 411440712 (by decide +kernel)
include s h eq in
private theorem c995 : Cut (present s) (2^405 ||| 2^831 ||| 2^1557 ||| 2^1600) 0 := manyCut s h eq {405,831,1557,1600} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c996 : Cut (present s) (2^405 ||| 2^833 ||| 2^1557 ||| 2^1600) 0 := manyCut s h eq {405,833,1557,1600} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c997 : Cut (present s) (2^677 ||| 2^845 ||| 2^855) 0 := manyCut s h eq {677,845,855} {2,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c998 : Cut (present s) (2^447 ||| 2^1582) 0 := pairCut s h eq 1582 447 75503176 (by decide +kernel)
include s h eq in
private theorem c999 : Cut (present s) (2^447 ||| 2^833 ||| 2^1605) 0 := manyCut s h eq {447,833,1605} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1000 : Cut (present s) (2^508 ||| 2^843 ||| 2^1557 ||| 2^1747) 0 := manyCut s h eq {508,843,1557,1747} {1,2,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1001 : Cut (present s) (2^508 ||| 2^843 ||| 2^898 ||| 2^1569) 0 := manyCut s h eq {508,843,898,1569} {0,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1002 : Cut (present s) (2^447 ||| 2^833 ||| 2^1607) 0 := manyCut s h eq {447,833,1607} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1003 : Cut (present s) (2^1641 ||| 2^1642) 0 := pairCut s h eq 1642 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c1004 : Cut (present s) (2^1558 ||| 2^1571 ||| 2^1641) 0 := manyCut s h eq {1558,1571,1641} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c1005 : Cut (present s) (2^1577 ||| 2^1641) 0 := pairCut s h eq 1577 1641 167777292 (by decide +kernel)
include s h eq in
private theorem c1006 : Cut (present s) (2^1641 ||| 2^1643) 0 := pairCut s h eq 1643 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c1007 : Cut (present s) (2^1641 ||| 2^1649) 0 := pairCut s h eq 1649 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c1008 : Cut (present s) (2^1641 ||| 2^1655) 0 := pairCut s h eq 1655 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c1009 : Cut (present s) (2^1641 ||| 2^1661) 0 := pairCut s h eq 1661 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c1010 : Cut (present s) (2^1641 ||| 2^1664) 0 := pairCut s h eq 1664 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c1011 : Cut (present s) (2^1641 ||| 2^1667) 0 := pairCut s h eq 1667 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c1012 : Cut (present s) (2^447 ||| 2^833 ||| 2^1790) 0 := manyCut s h eq {447,833,1790} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1013 : Cut (present s) (2^508 ||| 2^845 ||| 2^898 ||| 2^1569) 0 := manyCut s h eq {508,845,898,1569} {0,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1014 : Cut (present s) (2^508 ||| 2^845 ||| 2^898 ||| 2^1571) 0 := manyCut s h eq {508,845,898,1571} {0,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1015 : Cut (present s) (2^447 ||| 2^831 ||| 2^1601) 0 := manyCut s h eq {447,831,1601} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1016 : Cut (present s) (2^447 ||| 2^831 ||| 2^1790) 0 := manyCut s h eq {447,831,1790} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1017 : Cut (present s) (2^508 ||| 2^843 ||| 2^845 ||| 2^1569) 0 := manyCut s h eq {508,843,845,1569} {0,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1018 : Cut (present s) (2^508 ||| 2^843 ||| 2^845 ||| 2^1570) 0 := manyCut s h eq {508,843,845,1570} {0,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1019 : Cut (present s) (2^447 ||| 2^843 ||| 2^845 ||| 2^1600) 0 := manyCut s h eq {447,843,845,1600} {1,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1020 : Cut (present s) (2^508 ||| 2^677 ||| 2^1607) 0 := manyCut s h eq {508,677,1607} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1021 : Cut (present s) (2^447 ||| 2^508 ||| 2^843 ||| 2^941 ||| 2^1600) 0 := manyCut s h eq {447,508,843,941,1600} {1,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1022 : Cut (present s) (2^677 ||| 2^855 ||| 2^1034) 0 := manyCut s h eq {677,855,1034} {2,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1023 : Cut (present s) (2^639 ||| 2^833 ||| 2^1607) 0 := manyCut s h eq {639,833,1607} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1024 : Cut (present s) (2^508 ||| 2^677 ||| 2^1661) 0 := manyCut s h eq {508,677,1661} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1025 : Cut (present s) (2^639 ||| 2^833 ||| 2^1667) 0 := manyCut s h eq {639,833,1667} {1,3,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1026 : Cut (present s) (2^639 ||| 2^833 ||| 2^1790) 0 := manyCut s h eq {639,833,1790} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1027 : Cut (present s) (2^1559 ||| 2^1641 ||| 2^1747) 0 := manyCut s h eq {1559,1641,1747} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c1028 : Cut (present s) (2^725 ||| 2^801) 0 := pairCut s h eq 801 725 71309488 (by decide +kernel)
include s h eq in
private theorem c1029 : Cut (present s) (2^725 ||| 2^855) 0 := pairCut s h eq 855 725 135271692 (by decide +kernel)
include s h eq in
private theorem c1030 : Cut (present s) (2^725 ||| 2^891) 0 := pairCut s h eq 891 725 471931026 (by decide +kernel)
include s h eq in
private theorem c1031 : Cut (present s) (2^725 ||| 2^803) 0 := pairCut s h eq 803 725 71309488 (by decide +kernel)
include s h eq in
private theorem c1032 : Cut (present s) (2^725 ||| 2^851) 0 := pairCut s h eq 851 725 71310482 (by decide +kernel)
include s h eq in
private theorem c1033 : Cut (present s) (2^725 ||| 2^857) 0 := pairCut s h eq 857 725 75502860 (by decide +kernel)
include s h eq in
private theorem c1034 : Cut (present s) (2^725 ||| 2^893) 0 := pairCut s h eq 893 725 201332882 (by decide +kernel)
include s h eq in
private theorem c1035 : Cut (present s) (2^725 ||| 2^941) 0 := pairCut s h eq 941 725 3145776 (by decide +kernel)
include s h eq in
private theorem c1036 : Cut (present s) (2^725 ||| 2^1569) 0 := pairCut s h eq 1569 725 71309488 (by decide +kernel)
include s h eq in
private theorem c1037 : Cut (present s) (2^725 ||| 2^1570) 0 := pairCut s h eq 1570 725 71309488 (by decide +kernel)
include s h eq in
private theorem c1038 : Cut (present s) (2^725 ||| 2^1582) 0 := pairCut s h eq 1582 725 71308812 (by decide +kernel)
include s h eq in
private theorem c1039 : Cut (present s) (2^725 ||| 2^802) 0 := pairCut s h eq 802 725 71309488 (by decide +kernel)
include s h eq in
private theorem c1040 : Cut (present s) (2^725 ||| 2^1559) 0 := pairCut s h eq 1559 725 474028208 (by decide +kernel)
include s h eq in
private theorem c1041 : Cut (present s) (2^725 ||| 2^1577) 0 := pairCut s h eq 1577 725 340333580 (by decide +kernel)
include s h eq in
private theorem c1042 : Cut (present s) (2^725 ||| 2^1583) 0 := pairCut s h eq 1583 725 71309488 (by decide +kernel)
include s h eq in
private theorem c1043 : Cut (present s) (2^725 ||| 2^1595) 0 := pairCut s h eq 1595 725 68164626 (by decide +kernel)
include s h eq in
private theorem c1044 : Cut (present s) (2^725 ||| 2^1607) 0 := pairCut s h eq 1607 725 68164754 (by decide +kernel)
include s h eq in
private theorem c1045 : Cut (present s) (2^447 ||| 2^725) 0 := pairCut s h eq 447 725 9437328 (by decide +kernel)
include s h eq in
private theorem c1046 : Cut (present s) (2^459 ||| 2^725) 0 := pairCut s h eq 459 725 9437328 (by decide +kernel)
include s h eq in
private theorem c1047 : Cut (present s) (2^489 ||| 2^725) 0 := pairCut s h eq 489 725 347216050 (by decide +kernel)
include s h eq in
private theorem c1048 : Cut (present s) (2^495 ||| 2^508 ||| 2^725) 0 := manyCut s h eq {495,508,725} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1049 : Cut (present s) (2^513 ||| 2^725) 0 := pairCut s h eq 513 725 75503794 (by decide +kernel)
include s h eq in
private theorem c1050 : Cut (present s) (2^531 ||| 2^725) 0 := pairCut s h eq 531 725 3145776 (by decide +kernel)
include s h eq in
private theorem c1051 : Cut (present s) (2^591 ||| 2^725) 0 := pairCut s h eq 591 725 339810354 (by decide +kernel)
include s h eq in
private theorem c1052 : Cut (present s) (2^627 ||| 2^725) 0 := pairCut s h eq 627 725 9437328 (by decide +kernel)
include s h eq in
private theorem c1053 : Cut (present s) (2^636 ||| 2^725) 0 := pairCut s h eq 636 725 9437328 (by decide +kernel)
include s h eq in
private theorem c1054 : Cut (present s) (2^639 ||| 2^725) 0 := pairCut s h eq 639 725 9437328 (by decide +kernel)
include s h eq in
private theorem c1055 : Cut (present s) (2^675 ||| 2^725) 0 := pairCut s h eq 675 725 339811329 (by decide +kernel)
include s h eq in
private theorem c1056 : Cut (present s) (2^678 ||| 2^725) 0 := pairCut s h eq 678 725 284299506 (by decide +kernel)
include s h eq in
private theorem c1057 : Cut (present s) (2^508 ||| 2^687 ||| 2^725) 0 := manyCut s h eq {508,687,725} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1058 : Cut (present s) (2^696 ||| 2^725) 0 := pairCut s h eq 696 725 350753804 (by decide +kernel)
include s h eq in
private theorem c1059 : Cut (present s) (2^723 ||| 2^725) 0 := pairCut s h eq 723 725 3145776 (by decide +kernel)
include s h eq in
private theorem c1060 : Cut (present s) (2^405 ||| 2^826 ||| 2^1557 ||| 2^1600) 0 := manyCut s h eq {405,826,1557,1600} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1061 : Cut (present s) (2^725 ||| 2^892) 0 := pairCut s h eq 892 725 471931026 (by decide +kernel)
include s h eq in
private theorem c1062 : Cut (present s) (2^592 ||| 2^593) 0 := pairCut s h eq 593 592 271716402 (by decide +kernel)
include s h eq in
private theorem c1063 : Cut (present s) (2^592 ||| 2^629) 0 := pairCut s h eq 629 592 339811329 (by decide +kernel)
include s h eq in
private theorem c1064 : Cut (present s) (2^592 ||| 2^677) 0 := pairCut s h eq 677 592 339811329 (by decide +kernel)
include s h eq in
private theorem c1065 : Cut (present s) (2^592 ||| 2^725) 0 := pairCut s h eq 725 592 75502642 (by decide +kernel)
include s h eq in
private theorem c1066 : Cut (present s) (2^405 ||| 2^592) 0 := pairCut s h eq 405 592 8650884 (by decide +kernel)
include s h eq in
private theorem c1067 : Cut (present s) (2^447 ||| 2^592) 0 := pairCut s h eq 447 592 8650884 (by decide +kernel)
include s h eq in
private theorem c1068 : Cut (present s) (2^592 ||| 2^941) 0 := pairCut s h eq 941 592 403248432 (by decide +kernel)
include s h eq in
private theorem c1069 : Cut (present s) (2^592 ||| 2^1599) 0 := pairCut s h eq 1599 592 469833264 (by decide +kernel)
include s h eq in
private theorem c1070 : Cut (present s) (2^592 ||| 2^1605) 0 := pairCut s h eq 1605 592 474027058 (by decide +kernel)
include s h eq in
private theorem c1071 : Cut (present s) (2^592 ||| 2^1641) 0 := pairCut s h eq 1641 592 474027568 (by decide +kernel)
include s h eq in
private theorem c1072 : Cut (present s) (2^592 ||| 2^1653) 0 := pairCut s h eq 1653 592 470095408 (by decide +kernel)
include s h eq in
private theorem c1073 : Cut (present s) (2^592 ||| 2^1600) 0 := pairCut s h eq 1600 592 201332272 (by decide +kernel)
include s h eq in
private theorem c1074 : Cut (present s) (2^592 ||| 2^1606) 0 := pairCut s h eq 1606 592 75502642 (by decide +kernel)
include s h eq in
private theorem c1075 : Cut (present s) (2^592 ||| 2^1642) 0 := pairCut s h eq 1642 592 469833264 (by decide +kernel)
include s h eq in
private theorem c1076 : Cut (present s) (2^592 ||| 2^1654) 0 := pairCut s h eq 1654 592 201332272 (by decide +kernel)
include s h eq in
private theorem c1077 : Cut (present s) (2^592 ||| 2^1747) 0 := pairCut s h eq 1747 592 71309321 (by decide +kernel)
include s h eq in
private theorem c1078 : Cut (present s) (2^592 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {592,1557,1558} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1079 : Cut (present s) (2^495 ||| 2^592) 0 := pairCut s h eq 495 592 8650884 (by decide +kernel)
include s h eq in
private theorem c1080 : Cut (present s) (2^531 ||| 2^592) 0 := pairCut s h eq 531 592 142611504 (by decide +kernel)
include s h eq in
private theorem c1081 : Cut (present s) (2^591 ||| 2^592) 0 := pairCut s h eq 591 592 271716402 (by decide +kernel)
include s h eq in
private theorem c1082 : Cut (present s) (2^592 ||| 2^627) 0 := pairCut s h eq 627 592 339811329 (by decide +kernel)
include s h eq in
private theorem c1083 : Cut (present s) (2^592 ||| 2^636) 0 := pairCut s h eq 636 592 8650884 (by decide +kernel)
include s h eq in
private theorem c1084 : Cut (present s) (2^592 ||| 2^639) 0 := pairCut s h eq 639 592 8650884 (by decide +kernel)
include s h eq in
private theorem c1085 : Cut (present s) (2^592 ||| 2^675) 0 := pairCut s h eq 675 592 339811329 (by decide +kernel)
include s h eq in
private theorem c1086 : Cut (present s) (2^592 ||| 2^687) 0 := pairCut s h eq 687 592 8650884 (by decide +kernel)
include s h eq in
private theorem c1087 : Cut (present s) (2^592 ||| 2^723) 0 := pairCut s h eq 723 592 406918194 (by decide +kernel)
include s h eq in
private theorem c1088 : Cut (present s) (2^509 ||| 2^1606) 0 := pairCut s h eq 1606 509 75503122 (by decide +kernel)
include s h eq in
private theorem c1089 : Cut (present s) (2^593 ||| 2^628) 0 := pairCut s h eq 593 628 339811329 (by decide +kernel)
include s h eq in
private theorem c1090 : Cut (present s) (2^628 ||| 2^629) 0 := pairCut s h eq 629 628 271323180 (by decide +kernel)
include s h eq in
private theorem c1091 : Cut (present s) (2^628 ||| 2^677) 0 := pairCut s h eq 677 628 339811329 (by decide +kernel)
include s h eq in
private theorem c1092 : Cut (present s) (2^628 ||| 2^725) 0 := pairCut s h eq 725 628 9437328 (by decide +kernel)
include s h eq in
private theorem c1093 : Cut (present s) (2^628 ||| 2^831) 0 := pairCut s h eq 831 628 469832996 (by decide +kernel)
include s h eq in
private theorem c1094 : Cut (present s) (2^628 ||| 2^833) 0 := pairCut s h eq 833 628 469832996 (by decide +kernel)
include s h eq in
private theorem c1095 : Cut (present s) (2^628 ||| 2^855) 0 := pairCut s h eq 855 628 474027052 (by decide +kernel)
include s h eq in
private theorem c1096 : Cut (present s) (2^628 ||| 2^891) 0 := pairCut s h eq 891 628 474027300 (by decide +kernel)
include s h eq in
private theorem c1097 : Cut (present s) (2^628 ||| 2^939) 0 := pairCut s h eq 939 628 470881572 (by decide +kernel)
include s h eq in
private theorem c1098 : Cut (present s) (2^628 ||| 2^1032) 0 := pairCut s h eq 1032 628 71309315 (by decide +kernel)
include s h eq in
private theorem c1099 : Cut (present s) (2^628 ||| 2^941) 0 := pairCut s h eq 941 628 470881572 (by decide +kernel)
include s h eq in
private theorem c1100 : Cut (present s) (2^628 ||| 2^1034) 0 := pairCut s h eq 1034 628 71309315 (by decide +kernel)
include s h eq in
private theorem c1101 : Cut (present s) (2^447 ||| 2^628) 0 := pairCut s h eq 447 628 9437328 (by decide +kernel)
include s h eq in
private theorem c1102 : Cut (present s) (2^459 ||| 2^628) 0 := pairCut s h eq 459 628 9437328 (by decide +kernel)
include s h eq in
private theorem c1103 : Cut (present s) (2^495 ||| 2^628) 0 := pairCut s h eq 495 628 142611492 (by decide +kernel)
include s h eq in
private theorem c1104 : Cut (present s) (2^531 ||| 2^628) 0 := pairCut s h eq 531 628 9437328 (by decide +kernel)
include s h eq in
private theorem c1105 : Cut (present s) (2^591 ||| 2^628) 0 := pairCut s h eq 591 628 339811329 (by decide +kernel)
include s h eq in
private theorem c1106 : Cut (present s) (2^627 ||| 2^628) 0 := pairCut s h eq 627 628 271323180 (by decide +kernel)
include s h eq in
private theorem c1107 : Cut (present s) (2^628 ||| 2^636) 0 := pairCut s h eq 636 628 9437328 (by decide +kernel)
include s h eq in
private theorem c1108 : Cut (present s) (2^628 ||| 2^639) 0 := pairCut s h eq 639 628 9437328 (by decide +kernel)
include s h eq in
private theorem c1109 : Cut (present s) (2^628 ||| 2^675) 0 := pairCut s h eq 675 628 339811329 (by decide +kernel)
include s h eq in
private theorem c1110 : Cut (present s) (2^628 ||| 2^687) 0 := pairCut s h eq 687 628 406918188 (by decide +kernel)
include s h eq in
private theorem c1111 : Cut (present s) (2^628 ||| 2^723) 0 := pairCut s h eq 723 628 9437328 (by decide +kernel)
include s h eq in
private theorem c1112 : Cut (present s) (2^628 ||| 2^843 ||| 2^845) 0 := manyCut s h eq {628,843,845} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1113 : Cut (present s) (2^593 ||| 2^676) 0 := pairCut s h eq 593 676 339811329 (by decide +kernel)
include s h eq in
private theorem c1114 : Cut (present s) (2^629 ||| 2^676) 0 := pairCut s h eq 629 676 339811329 (by decide +kernel)
include s h eq in
private theorem c1115 : Cut (present s) (2^676 ||| 2^677) 0 := pairCut s h eq 677 676 339811329 (by decide +kernel)
include s h eq in
private theorem c1116 : Cut (present s) (2^676 ||| 2^725) 0 := pairCut s h eq 725 676 341908481 (by decide +kernel)
include s h eq in
private theorem c1117 : Cut (present s) (2^676 ||| 2^790) 0 := pairCut s h eq 790 676 469832966 (by decide +kernel)
include s h eq in
private theorem c1118 : Cut (present s) (2^676 ||| 2^808) 0 := pairCut s h eq 808 676 469832716 (by decide +kernel)
include s h eq in
private theorem c1119 : Cut (present s) (2^676 ||| 2^826) 0 := pairCut s h eq 826 676 339940370 (by decide +kernel)
include s h eq in
private theorem c1120 : Cut (present s) (2^676 ||| 2^849) 0 := pairCut s h eq 849 676 71308562 (by decide +kernel)
include s h eq in
private theorem c1121 : Cut (present s) (2^491 ||| 2^676 ||| 2^855) 0 := manyCut s h eq {491,676,855} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1122 : Cut (present s) (2^676 ||| 2^1581) 0 := pairCut s h eq 1581 676 71308812 (by decide +kernel)
include s h eq in
private theorem c1123 : Cut (present s) (2^491 ||| 2^676 ||| 2^1641) 0 := manyCut s h eq {491,676,1641} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1124 : Cut (present s) (2^676 ||| 2^1606) 0 := pairCut s h eq 1606 676 75503122 (by decide +kernel)
include s h eq in
private theorem c1125 : Cut (present s) (2^491 ||| 2^676 ||| 2^1642) 0 := manyCut s h eq {491,676,1642} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1126 : Cut (present s) (2^676 ||| 2^1577) 0 := pairCut s h eq 1577 676 340333580 (by decide +kernel)
include s h eq in
private theorem c1127 : Cut (present s) (2^676 ||| 2^1613) 0 := pairCut s h eq 1613 676 474027544 (by decide +kernel)
include s h eq in
private theorem c1128 : Cut (present s) (2^491 ||| 2^495 ||| 2^676) 0 := manyCut s h eq {491,495,676} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1129 : Cut (present s) (2^491 ||| 2^507 ||| 2^676) 0 := manyCut s h eq {491,507,676} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1130 : Cut (present s) (2^491 ||| 2^531 ||| 2^676) 0 := manyCut s h eq {491,531,676} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1131 : Cut (present s) (2^591 ||| 2^676) 0 := pairCut s h eq 591 676 339811329 (by decide +kernel)
include s h eq in
private theorem c1132 : Cut (present s) (2^627 ||| 2^676) 0 := pairCut s h eq 627 676 339811329 (by decide +kernel)
include s h eq in
private theorem c1133 : Cut (present s) (2^636 ||| 2^676) 0 := pairCut s h eq 636 676 75506718 (by decide +kernel)
include s h eq in
private theorem c1134 : Cut (present s) (2^675 ||| 2^676) 0 := pairCut s h eq 675 676 339811329 (by decide +kernel)
include s h eq in
private theorem c1135 : Cut (present s) (2^676 ||| 2^687) 0 := pairCut s h eq 687 676 341908481 (by decide +kernel)
include s h eq in
private theorem c1136 : Cut (present s) (2^676 ||| 2^723) 0 := pairCut s h eq 723 676 341908481 (by decide +kernel)
include s h eq in
private theorem c1137 : Cut (present s) (2^676 ||| 2^1558 ||| 2^1605) 0 := manyCut s h eq {676,1558,1605} {1,2,4} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1138 : Cut (present s) (2^491 ||| 2^801 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {491,801,1557,1558} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1139 : Cut (present s) (2^491 ||| 2^801 ||| 2^1558 ||| 2^1559) 0 := manyCut s h eq {491,801,1558,1559} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1140 : Cut (present s) (2^491 ||| 2^801 ||| 2^1558 ||| 2^1667) 0 := manyCut s h eq {491,801,1558,1667} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1141 : Cut (present s) (2^491 ||| 2^803 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {491,803,1557,1558} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1142 : Cut (present s) (2^790 ||| 2^803) 0 := pairCut s h eq 790 803 16908546 (by decide +kernel)
include s h eq in
private theorem c1143 : Cut (present s) (2^803 ||| 2^826) 0 := pairCut s h eq 826 803 16908546 (by decide +kernel)
include s h eq in
private theorem c1144 : Cut (present s) (2^803 ||| 2^874) 0 := pairCut s h eq 874 803 16908546 (by decide +kernel)
include s h eq in
private theorem c1145 : Cut (present s) (2^803 ||| 2^895) 0 := pairCut s h eq 895 803 16908546 (by decide +kernel)
include s h eq in
private theorem c1146 : Cut (present s) (2^803 ||| 2^898) 0 := pairCut s h eq 898 803 16908546 (by decide +kernel)
include s h eq in
private theorem c1147 : Cut (present s) (2^676 ||| 2^1024) 0 := pairCut s h eq 1024 676 71310401 (by decide +kernel)
include s h eq in
private theorem c1148 : Cut (present s) (2^803 ||| 2^1571) 0 := pairCut s h eq 803 1571 271847476 (by decide +kernel)
include s h eq in
private theorem c1149 : Cut (present s) (2^491 ||| 2^801 ||| 2^1557 ||| 2^1667) 0 := manyCut s h eq {491,801,1557,1667} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1150 : Cut (present s) (2^803 ||| 2^1667) 0 := pairCut s h eq 803 1667 336272448 (by decide +kernel)
include s h eq in
private theorem c1151 : Cut (present s) (2^491 ||| 2^802 ||| 2^1557 ||| 2^1667) 0 := manyCut s h eq {491,802,1557,1667} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1152 : Cut (present s) (2^491 ||| 2^850 ||| 2^1557 ||| 2^1667) 0 := manyCut s h eq {491,850,1557,1667} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1153 : Cut (present s) (2^491 ||| 2^676 ||| 2^874) 0 := manyCut s h eq {491,676,874} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1154 : Cut (present s) (2^447 ||| 2^491 ||| 2^1034 ||| 2^1557 ||| 2^1600) 0 := manyCut s h eq {447,491,1034,1557,1600} {3,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1155 : Cut (present s) (2^491 ||| 2^676 ||| 2^856) 0 := manyCut s h eq {491,676,856} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1156 : Cut (present s) (2^676 ||| 2^1605 ||| 2^1747) 0 := manyCut s h eq {676,1605,1747} {1,2,4} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1157 : Cut (present s) (2^826 ||| 2^1747) 0 := pairCut s h eq 826 1747 67246664 (by decide +kernel)
include s h eq in
private theorem c1158 : Cut (present s) (2^844 ||| 2^1747) 0 := pairCut s h eq 844 1747 507648578 (by decide +kernel)
include s h eq in
private theorem c1159 : Cut (present s) (2^874 ||| 2^1747) 0 := pairCut s h eq 874 1747 474094152 (by decide +kernel)
include s h eq in
private theorem c1160 : Cut (present s) (2^1557 ||| 2^1655 ||| 2^1747) 0 := manyCut s h eq {1557,1655,1747} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1161 : Cut (present s) (2^855 ||| 2^1653) 0 := pairCut s h eq 855 1653 67378468 (by decide +kernel)
include s h eq in
private theorem c1162 : Cut (present s) (2^459 ||| 2^1747) 0 := pairCut s h eq 1747 459 345511490 (by decide +kernel)
include s h eq in
private theorem c1163 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1664) 0 := manyCut s h eq {1557,1558,1664} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c1164 : Cut (present s) (2^843 ||| 2^845 ||| 2^892) 0 := manyCut s h eq {843,845,892} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c1165 : Cut (present s) (2^940 ||| 2^1571) 0 := pairCut s h eq 940 1571 100668468 (by decide +kernel)
include s h eq in
private theorem c1166 : Cut (present s) (2^1021 ||| 2^1571) 0 := pairCut s h eq 1021 1571 138417444 (by decide +kernel)
include s h eq in
private theorem c1167 : Cut (present s) (2^509 ||| 2^676 ||| 2^891) 0 := manyCut s h eq {509,676,891} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1168 : Cut (present s) (2^676 ||| 2^1582) 0 := pairCut s h eq 1582 676 71308812 (by decide +kernel)
include s h eq in
private theorem c1169 : Cut (present s) (2^676 ||| 2^1595) 0 := pairCut s h eq 1595 676 474027026 (by decide +kernel)
include s h eq in
private theorem c1170 : Cut (present s) (2^489 ||| 2^509 ||| 2^676) 0 := manyCut s h eq {489,509,676} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1171 : Cut (present s) (2^495 ||| 2^509 ||| 2^676) 0 := manyCut s h eq {495,509,676} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1172 : Cut (present s) (2^509 ||| 2^531 ||| 2^676) 0 := manyCut s h eq {509,531,676} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1173 : Cut (present s) (2^509 ||| 2^676 ||| 2^1605) 0 := manyCut s h eq {509,676,1605} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1174 : Cut (present s) (2^509 ||| 2^676 ||| 2^892) 0 := manyCut s h eq {509,676,892} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1175 : Cut (present s) (2^509 ||| 2^676 ||| 2^1607) 0 := manyCut s h eq {509,676,1607} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1176 : Cut (present s) (2^509 ||| 2^676 ||| 2^1661) 0 := manyCut s h eq {509,676,1661} {1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1177 : Cut (present s) (2^447 ||| 2^833 ||| 2^1667) 0 := manyCut s h eq {447,833,1667} {1,3,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1178 : Cut (present s) (2^447 ||| 2^833 ||| 2^1793) 0 := manyCut s h eq {447,833,1793} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1179 : Cut (present s) (2^447 ||| 2^833 ||| 2^1558 ||| 2^1559) 0 := manyCut s h eq {447,833,1558,1559} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1180 : Cut (present s) (2^1558 ||| 2^1559 ||| 2^1569) 0 := manyCut s h eq {1558,1559,1569} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c1181 : Cut (present s) (2^1569 ||| 2^1570) 0 := pairCut s h eq 1570 1569 271847476 (by decide +kernel)
include s h eq in
private theorem c1182 : Cut (present s) (2^1559 ||| 2^1569 ||| 2^1642) 0 := manyCut s h eq {1559,1569,1642} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c1183 : Cut (present s) (2^1569 ||| 2^1571) 0 := pairCut s h eq 1569 1571 271847476 (by decide +kernel)
include s h eq in
private theorem c1184 : Cut (present s) (2^1570 ||| 2^1571) 0 := pairCut s h eq 1570 1571 271847476 (by decide +kernel)
include s h eq in
private theorem c1185 : Cut (present s) (2^1557 ||| 2^1571 ||| 2^1642) 0 := manyCut s h eq {1557,1571,1642} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c1186 : Cut (present s) (2^1557 ||| 2^1559 ||| 2^1642) 0 := manyCut s h eq {1557,1559,1642} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c1187 : Cut (present s) (2^676 ||| 2^845 ||| 2^855) 0 := manyCut s h eq {676,845,855} {2,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1188 : Cut (present s) (2^676 ||| 2^845 ||| 2^856) 0 := manyCut s h eq {676,845,856} {2,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1189 : Cut (present s) (2^10 ||| 2^874) 0 := pairCut s h eq 10 874 335748097 (by decide +kernel)
include s h eq in
private theorem c1190 : Cut (present s) (2^16 ||| 2^874) 0 := pairCut s h eq 16 874 469834018 (by decide +kernel)
include s h eq in
private theorem c1191 : Cut (present s) (2^19 ||| 2^405 ||| 2^1557) 0 := manyCut s h eq {19,405,1557} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1192 : Cut (present s) (2^22 ||| 2^1600) 0 := pairCut s h eq 22 1600 201333296 (by decide +kernel)
include s h eq in
private theorem c1193 : Cut (present s) (2^28 ||| 2^874) 0 := pairCut s h eq 28 874 469834018 (by decide +kernel)
include s h eq in
private theorem c1194 : Cut (present s) (2^31 ||| 2^1664) 0 := pairCut s h eq 31 1664 470424112 (by decide +kernel)
include s h eq in
private theorem c1195 : Cut (present s) (2^34 ||| 2^1600) 0 := pairCut s h eq 34 1600 469834288 (by decide +kernel)
include s h eq in
private theorem c1196 : Cut (present s) (2^40 ||| 2^1664) 0 := pairCut s h eq 40 1664 470555184 (by decide +kernel)
include s h eq in
private theorem c1197 : Cut (present s) (2^46 ||| 2^1664) 0 := pairCut s h eq 46 1664 470555184 (by decide +kernel)
include s h eq in
private theorem c1198 : Cut (present s) (2^52 ||| 2^874) 0 := pairCut s h eq 52 874 469834018 (by decide +kernel)
include s h eq in
private theorem c1199 : Cut (present s) (2^58 ||| 2^1664) 0 := pairCut s h eq 58 1664 470948392 (by decide +kernel)
include s h eq in
private theorem c1200 : Cut (present s) (2^61 ||| 2^1600) 0 := pairCut s h eq 61 1600 201333792 (by decide +kernel)
include s h eq in
private theorem c1201 : Cut (present s) (2^64 ||| 2^874) 0 := pairCut s h eq 64 874 469834018 (by decide +kernel)
include s h eq in
private theorem c1202 : Cut (present s) (2^70 ||| 2^405 ||| 2^1557) 0 := manyCut s h eq {70,405,1557} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1203 : Cut (present s) (2^73 ||| 2^843 ||| 2^845) 0 := manyCut s h eq {73,843,845} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1204 : Cut (present s) (2^76 ||| 2^874) 0 := pairCut s h eq 76 874 469834018 (by decide +kernel)
include s h eq in
private theorem c1205 : Cut (present s) (2^82 ||| 2^843 ||| 2^845) 0 := manyCut s h eq {82,843,845} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1206 : Cut (present s) (2^88 ||| 2^676 ||| 2^874) 0 := manyCut s h eq {88,676,874} {2,3,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1207 : Cut (present s) (2^100 ||| 2^874) 0 := pairCut s h eq 100 874 201333761 (by decide +kernel)
include s h eq in
private theorem c1208 : Cut (present s) (2^103 ||| 2^676) 0 := pairCut s h eq 103 676 469833793 (by decide +kernel)
include s h eq in
private theorem c1209 : Cut (present s) (2^106 ||| 2^874) 0 := pairCut s h eq 106 874 404954113 (by decide +kernel)
include s h eq in
private theorem c1210 : Cut (present s) (2^112 ||| 2^676) 0 := pairCut s h eq 112 676 201333761 (by decide +kernel)
include s h eq in
private theorem c1211 : Cut (present s) (2^115 ||| 2^676) 0 := pairCut s h eq 115 676 472127553 (by decide +kernel)
include s h eq in
private theorem c1212 : Cut (present s) (2^118 ||| 2^405 ||| 2^1557) 0 := manyCut s h eq {118,405,1557} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1213 : Cut (present s) (2^121 ||| 2^676) 0 := pairCut s h eq 121 676 469833793 (by decide +kernel)
include s h eq in
private theorem c1214 : Cut (present s) (2^124 ||| 2^676) 0 := pairCut s h eq 124 676 201333761 (by decide +kernel)
include s h eq in
private theorem c1215 : Cut (present s) (2^127 ||| 2^509 ||| 2^1664) 0 := manyCut s h eq {127,509,1664} {3,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1216 : Cut (present s) (2^130 ||| 2^509 ||| 2^1664) 0 := manyCut s h eq {130,509,1664} {3,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1217 : Cut (present s) (2^148 ||| 2^1600) 0 := pairCut s h eq 148 1600 372251696 (by decide +kernel)
include s h eq in
private theorem c1218 : Cut (present s) (2^172 ||| 2^1664) 0 := pairCut s h eq 172 1664 100670008 (by decide +kernel)
include s h eq in
private theorem c1219 : Cut (present s) (2^199 ||| 2^1664) 0 := pairCut s h eq 199 1664 474092545 (by decide +kernel)
include s h eq in
private theorem c1220 : Cut (present s) (2^205 ||| 2^1600) 0 := pairCut s h eq 205 1600 469834288 (by decide +kernel)
include s h eq in
private theorem c1221 : Cut (present s) (2^211 ||| 2^405 ||| 2^1557) 0 := manyCut s h eq {211,405,1557} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1222 : Cut (present s) (2^217 ||| 2^1664) 0 := pairCut s h eq 217 1664 373822465 (by decide +kernel)
include s h eq in
private theorem c1223 : Cut (present s) (2^241 ||| 2^874) 0 := pairCut s h eq 241 874 335747362 (by decide +kernel)
include s h eq in
private theorem c1224 : Cut (present s) (2^253 ||| 2^1664) 0 := pairCut s h eq 253 1664 371726888 (by decide +kernel)
include s h eq in
private theorem c1225 : Cut (present s) (2^256 ||| 2^874) 0 := pairCut s h eq 256 874 469834018 (by decide +kernel)
include s h eq in
private theorem c1226 : Cut (present s) (2^265 ||| 2^843 ||| 2^845) 0 := manyCut s h eq {265,843,845} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1227 : Cut (present s) (2^289 ||| 2^1664) 0 := pairCut s h eq 289 1664 505418753 (by decide +kernel)
include s h eq in
private theorem c1228 : Cut (present s) (2^295 ||| 2^676) 0 := pairCut s h eq 295 676 201333761 (by decide +kernel)
include s h eq in
private theorem c1229 : Cut (present s) (2^301 ||| 2^676) 0 := pairCut s h eq 301 676 201333761 (by decide +kernel)
include s h eq in
private theorem c1230 : Cut (present s) (2^304 ||| 2^1664) 0 := pairCut s h eq 304 1664 505943105 (by decide +kernel)
include s h eq in
private theorem c1231 : Cut (present s) (2^307 ||| 2^874) 0 := pairCut s h eq 307 874 338040102 (by decide +kernel)
include s h eq in
private theorem c1232 : Cut (present s) (2^313 ||| 2^676) 0 := pairCut s h eq 313 676 201333761 (by decide +kernel)
include s h eq in
private theorem c1233 : Cut (present s) (2^340 ||| 2^1664) 0 := pairCut s h eq 340 1664 100668481 (by decide +kernel)
include s h eq in
private theorem c1234 : Cut (present s) (2^509 ||| 2^845 ||| 2^1557 ||| 2^1747) 0 := manyCut s h eq {509,845,1557,1747} {1,2,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1235 : Cut (present s) (2^447 ||| 2^831 ||| 2^1557 ||| 2^1559) 0 := manyCut s h eq {447,831,1557,1559} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1236 : Cut (present s) (2^447 ||| 2^831 ||| 2^1667) 0 := manyCut s h eq {447,831,1667} {1,3,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1237 : Cut (present s) (2^447 ||| 2^831 ||| 2^1793) 0 := manyCut s h eq {447,831,1793} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1238 : Cut (present s) (2^826 ||| 2^1569) 0 := pairCut s h eq 826 1569 67246664 (by decide +kernel)
include s h eq in
private theorem c1239 : Cut (present s) (2^509 ||| 2^845 ||| 2^898 ||| 2^1569) 0 := manyCut s h eq {509,845,898,1569} {0,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1240 : Cut (present s) (2^940 ||| 2^1569) 0 := pairCut s h eq 940 1569 100668468 (by decide +kernel)
include s h eq in
private theorem c1241 : Cut (present s) (2^1021 ||| 2^1569) 0 := pairCut s h eq 1021 1569 138417444 (by decide +kernel)
include s h eq in
private theorem c1242 : Cut (present s) (2^509 ||| 2^676 ||| 2^831 ||| 2^1570 ||| 2^1641) 0 := manyCut s h eq {509,676,831,1570,1641} {2,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c1243 : Cut (present s) (2^447 ||| 2^509 ||| 2^831 ||| 2^845 ||| 2^1747) 0 := manyCut s h eq {447,509,831,845,1747} {1,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1244 : Cut (present s) (2^447 ||| 2^874 ||| 2^1641) 0 := manyCut s h eq {447,874,1641} {2,3,4} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1245 : Cut (present s) (2^509 ||| 2^843 ||| 2^845 ||| 2^1569) 0 := manyCut s h eq {509,843,845,1569} {0,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1246 : Cut (present s) (2^509 ||| 2^843 ||| 2^845 ||| 2^1570) 0 := manyCut s h eq {509,843,845,1570} {0,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1247 : Cut (present s) (2^509 ||| 2^676 ||| 2^843 ||| 2^845 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {509,676,843,845,1557,1558} {1,2} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1248 : Cut (present s) (2^874 ||| 2^1570) 0 := pairCut s h eq 1570 874 201332296 (by decide +kernel)
include s h eq in
private theorem c1249 : Cut (present s) (2^447 ||| 2^874 ||| 2^1642) 0 := manyCut s h eq {447,874,1642} {2,3,4} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1250 : Cut (present s) (2^639 ||| 2^874 ||| 2^1641) 0 := manyCut s h eq {639,874,1641} {2,3,4} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1251 : Cut (present s) (2^509 ||| 2^845 ||| 2^898 ||| 2^1571) 0 := manyCut s h eq {509,845,898,1571} {0,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1252 : Cut (present s) (2^639 ||| 2^874 ||| 2^1642) 0 := manyCut s h eq {639,874,1642} {2,3,4} {0} 1 (by decide +kernel)
include s h eq in
private theorem c1253 : Cut (present s) (2^509 ||| 2^676 ||| 2^843 ||| 2^845 ||| 2^1557 ||| 2^1559) 0 := manyCut s h eq {509,676,843,845,1557,1559} {1,2} {2} 1 (by decide +kernel)
include s h eq in
private theorem c1254 : Cut (present s) (2^509 ||| 2^843 ||| 2^845 ||| 2^1667) 0 := manyCut s h eq {509,843,845,1667} {0,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c1255 : Cut (present s) (2^509 ||| 2^688) 0 := pairCut s h eq 509 688 75503788 (by decide +kernel)
include s h eq in
private theorem c1256 : Cut (present s) (2^593 ||| 2^688) 0 := pairCut s h eq 593 688 8650884 (by decide +kernel)
include s h eq in
private theorem c1257 : Cut (present s) (2^629 ||| 2^688) 0 := pairCut s h eq 629 688 339810348 (by decide +kernel)
include s h eq in
private theorem c1258 : Cut (present s) (2^677 ||| 2^688) 0 := pairCut s h eq 677 688 339811329 (by decide +kernel)
include s h eq in
private theorem c1259 : Cut (present s) (2^688 ||| 2^801) 0 := pairCut s h eq 801 688 71309476 (by decide +kernel)
include s h eq in
private theorem c1260 : Cut (present s) (2^688 ||| 2^803) 0 := pairCut s h eq 803 688 71309476 (by decide +kernel)
include s h eq in
private theorem c1261 : Cut (present s) (2^688 ||| 2^1569) 0 := pairCut s h eq 1569 688 71309476 (by decide +kernel)
include s h eq in
private theorem c1262 : Cut (present s) (2^688 ||| 2^1570) 0 := pairCut s h eq 1570 688 71309476 (by decide +kernel)
include s h eq in
private theorem c1263 : Cut (present s) (2^688 ||| 2^1582) 0 := pairCut s h eq 1582 688 71310476 (by decide +kernel)
include s h eq in
private theorem c1264 : Cut (present s) (2^688 ||| 2^802) 0 := pairCut s h eq 802 688 71309476 (by decide +kernel)
include s h eq in
private theorem c1265 : Cut (present s) (2^688 ||| 2^808) 0 := pairCut s h eq 808 688 67378188 (by decide +kernel)
include s h eq in
private theorem c1266 : Cut (present s) (2^688 ||| 2^826) 0 := pairCut s h eq 826 688 339940370 (by decide +kernel)
include s h eq in
private theorem c1267 : Cut (present s) (2^688 ||| 2^1571) 0 := pairCut s h eq 1571 688 71309476 (by decide +kernel)
include s h eq in
private theorem c1268 : Cut (present s) (2^405 ||| 2^688) 0 := pairCut s h eq 405 688 8650884 (by decide +kernel)
include s h eq in
private theorem c1269 : Cut (present s) (2^447 ||| 2^688) 0 := pairCut s h eq 447 688 8650884 (by decide +kernel)
include s h eq in
private theorem c1270 : Cut (present s) (2^688 ||| 2^849) 0 := pairCut s h eq 849 688 71308562 (by decide +kernel)
include s h eq in
private theorem c1271 : Cut (present s) (2^688 ||| 2^1032) 0 := pairCut s h eq 1032 688 71309476 (by decide +kernel)
include s h eq in
private theorem c1272 : Cut (present s) (2^688 ||| 2^1034) 0 := pairCut s h eq 1034 688 71309476 (by decide +kernel)
include s h eq in
private theorem c1273 : Cut (present s) (2^688 ||| 2^1606) 0 := pairCut s h eq 1606 688 75503122 (by decide +kernel)
include s h eq in
private theorem c1274 : Cut (present s) (2^688 ||| 2^1642) 0 := pairCut s h eq 1642 688 201332876 (by decide +kernel)
include s h eq in
private theorem c1275 : Cut (present s) (2^688 ||| 2^1654) 0 := pairCut s h eq 1654 688 2359332 (by decide +kernel)
include s h eq in
private theorem c1276 : Cut (present s) (2^688 ||| 2^844) 0 := pairCut s h eq 844 688 474028196 (by decide +kernel)
include s h eq in
private theorem c1277 : Cut (present s) (2^688 ||| 2^850) 0 := pairCut s h eq 850 688 71309476 (by decide +kernel)
include s h eq in
private theorem c1278 : Cut (present s) (2^688 ||| 2^856) 0 := pairCut s h eq 856 688 67378316 (by decide +kernel)
include s h eq in
private theorem c1279 : Cut (present s) (2^688 ||| 2^874) 0 := pairCut s h eq 874 688 201332876 (by decide +kernel)
include s h eq in
private theorem c1280 : Cut (present s) (2^495 ||| 2^688) 0 := pairCut s h eq 495 688 2359332 (by decide +kernel)
include s h eq in
private theorem c1281 : Cut (present s) (2^507 ||| 2^688) 0 := pairCut s h eq 507 688 346822828 (by decide +kernel)
include s h eq in
private theorem c1282 : Cut (present s) (2^491 ||| 2^531 ||| 2^688) 0 := manyCut s h eq {491,531,688} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1283 : Cut (present s) (2^591 ||| 2^688) 0 := pairCut s h eq 591 688 8650884 (by decide +kernel)
include s h eq in
private theorem c1284 : Cut (present s) (2^627 ||| 2^688) 0 := pairCut s h eq 627 688 339810348 (by decide +kernel)
include s h eq in
private theorem c1285 : Cut (present s) (2^636 ||| 2^688) 0 := pairCut s h eq 636 688 8650884 (by decide +kernel)
include s h eq in
private theorem c1286 : Cut (present s) (2^639 ||| 2^688) 0 := pairCut s h eq 639 688 8650884 (by decide +kernel)
include s h eq in
private theorem c1287 : Cut (present s) (2^675 ||| 2^688) 0 := pairCut s h eq 675 688 339811329 (by decide +kernel)
include s h eq in
private theorem c1288 : Cut (present s) (2^687 ||| 2^688) 0 := pairCut s h eq 687 688 2359332 (by decide +kernel)
include s h eq in
private theorem c1289 : Cut (present s) (2^491 ||| 2^688 ||| 2^723) 0 := manyCut s h eq {491,688,723} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c1290 : Cut (present s) (2^688 ||| 2^1605) 0 := pairCut s h eq 1605 688 134485522 (by decide +kernel)
include s h eq in
private theorem c1291 : Cut (present s) (2^688 ||| 2^1641) 0 := pairCut s h eq 1641 688 471931020 (by decide +kernel)
include s h eq in
private theorem c1292 : Cut (present s) (2^417 ||| 2^801) 0 := pairCut s h eq 801 417 271847476 (by decide +kernel)
include s h eq in
private theorem c1293 : Cut (present s) (2^417 ||| 2^803) 0 := pairCut s h eq 803 417 271847476 (by decide +kernel)
include s h eq in
private theorem c1294 : Cut (present s) (2^417 ||| 2^1569) 0 := pairCut s h eq 1569 417 271847476 (by decide +kernel)
include s h eq in
private theorem c1295 : Cut (present s) (2^417 ||| 2^725 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {417,725,1557,1558} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1296 : Cut (present s) (2^725 ||| 2^1747) 0 := pairCut s h eq 1747 725 71309488 (by decide +kernel)
include s h eq in
private theorem c1297 : Cut (present s) (2^688 ||| 2^1643) 0 := pairCut s h eq 1643 688 471931020 (by decide +kernel)
include s h eq in
private theorem c1298 : Cut (present s) (2^688 ||| 2^1655) 0 := pairCut s h eq 1655 688 2359332 (by decide +kernel)
include s h eq in
private theorem c1299 : Cut (present s) (2^725 ||| 2^1661) 0 := pairCut s h eq 1661 725 201332882 (by decide +kernel)
include s h eq in
private theorem c1300 : Cut (present s) (2^417 ||| 2^688 ||| 2^843 ||| 2^845) 0 := manyCut s h eq {417,688,843,845} {2,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c1301 : Cut (present s) (2^725 ||| 2^916) 0 := pairCut s h eq 916 725 3145776 (by decide +kernel)
include s h eq in
private theorem c1302 : Cut (present s) (2^725 ||| 2^940) 0 := pairCut s h eq 940 725 3145776 (by decide +kernel)
include s h eq in
private theorem c1303 : Cut (present s) (2^417 ||| 2^1790) 0 := pairCut s h eq 1790 417 344593968 (by decide +kernel)
include s h eq in
private theorem c1304 : Cut (present s) (2^417 ||| 2^1793) 0 := pairCut s h eq 1793 417 340334730 (by decide +kernel)
include s h eq in
private theorem c1305 : Cut (present s) (2^629 ||| 2^724) 0 := pairCut s h eq 629 724 9437328 (by decide +kernel)
include s h eq in
private theorem c1306 : Cut (present s) (2^724 ||| 2^1558) 0 := pairCut s h eq 1558 724 167778480 (by decide +kernel)
include s h eq in
private theorem c1307 : Cut (present s) (2^724 ||| 2^1570) 0 := pairCut s h eq 1570 724 71309488 (by decide +kernel)
include s h eq in
private theorem c1308 : Cut (present s) (2^724 ||| 2^1582) 0 := pairCut s h eq 1582 724 71308812 (by decide +kernel)
include s h eq in
private theorem c1309 : Cut (present s) (2^724 ||| 2^1600) 0 := pairCut s h eq 1600 724 347086384 (by decide +kernel)
include s h eq in
private theorem c1310 : Cut (present s) (2^724 ||| 2^1606) 0 := pairCut s h eq 1606 724 68164754 (by decide +kernel)
include s h eq in
private theorem c1311 : Cut (present s) (2^724 ||| 2^1642) 0 := pairCut s h eq 1642 724 342892080 (by decide +kernel)
include s h eq in
private theorem c1312 : Cut (present s) (2^724 ||| 2^1654) 0 := pairCut s h eq 1654 724 69213744 (by decide +kernel)
include s h eq in
private theorem c1313 : Cut (present s) (2^724 ||| 2^1747) 0 := pairCut s h eq 1747 724 71309488 (by decide +kernel)
include s h eq in
private theorem c1314 : Cut (present s) (2^1746) (2^831) := propagate (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 843 (c302 s h eq) (add 849 (c346 s h eq) (add 891 (c351 s h eq) (add 801 (c529 s h eq) (add 855 (c774 s h eq) (add 939 (c775 s h eq) (add 1032 (c776 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1315 : Cut (present s) (2^593 ||| 2^1793) (2^1582 ||| 2^1558 ||| 2^724 ||| 2^688 ||| 2^508) := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 1747 (c898 s h eq) (add 1654 (c765 s h eq) (add 1600 (c695 s h eq) (add 1606 (c959 s h eq) (add 1642 (c960 s h eq) (add 592 (c1062 s h eq) (add 628 (c1089 s h eq) (add 676 (c1113 s h eq) (add 1570 (c7 s h) (add 490 (c1 s h) (add 0 (c255 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1316 : Cut (present s) (2^490 ||| 2^1793) (2^1582 ||| 2^1558) := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1747 (c898 s h eq) (add 1654 (c765 s h eq) (add 1600 (c695 s h eq) (add 1570 (c255 s h eq) (add 1606 (c257 s h eq) (add 1642 (c258 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1317 : Cut (present s) (2^629) (2^724 ||| 2^688 ||| 2^508 ||| 2^490) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 592 (c1063 s h eq) (add 628 (c1090 s h eq) (add 676 (c1114 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1318 : Cut (present s) (2^628 ||| 2^1793) (2^696 ||| 2^678 ||| 2^531 ||| 2^513 ||| 2^507 ||| 2^489 ||| 2^459 ||| 2^405) := propagate (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 417 (c1304 s h eq) (add 639 (c645 s h eq) (add 447 (c1101 s h eq) (add 495 (c1103 s h eq) (add 591 (c1105 s h eq) (add 627 (c1106 s h eq) (add 636 (c1107 s h eq) (add 675 (c1109 s h eq) (add 687 (c1110 s h eq) (add 723 (c1111 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1319 : Cut (present s) (2^592 ||| 2^1793) (2^1582 ||| 2^1570 ||| 2^1558) := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1747 (c898 s h eq) (add 1654 (c765 s h eq) (add 1600 (c695 s h eq) (add 1606 (c1074 s h eq) (add 1642 (c1075 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1320 : Cut (present s) (2^491 ||| 2^676 ||| 2^1793) (2^1746 ||| 2^1653) := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1582 (c1168 s h eq) (add 1606 (c1124 s h eq) (add 1747 (c898 s h eq) (add 1654 (c765 s h eq) (add 1581 (c723 s h eq) (add 1600 (c695 s h eq) (add 1599 (c415 s h eq) (add 1569 (c797 s h eq) (add 1570 (c798 s h eq) (add 1641 (c1123 s h eq) (add 1642 (c1125 s h eq) (add 1558 (c7 s h) (add 1557 (c444 s h eq) (add 1605 (c1137 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1321 : Cut (present s) (2^725 ||| 2^1793) (2^1746 ||| 2^1653 ||| 2^724 ||| 2^688 ||| 2^676 ||| 2^495) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 417 (c1304 s h eq) (add 1747 (c898 s h eq) (add 1654 (c765 s h eq) (add 1581 (c723 s h eq) (add 1600 (c695 s h eq) (add 639 (c645 s h eq) (add 1599 (c415 s h eq) (add 490 (c253 s h eq) (add 1569 (c1036 s h eq) (add 1570 (c1037 s h eq) (add 1582 (c1038 s h eq) (add 447 (c1045 s h eq) (add 459 (c1046 s h eq) (add 489 (c1047 s h eq) (add 513 (c1049 s h eq) (add 531 (c1050 s h eq) (add 591 (c1051 s h eq) (add 627 (c1052 s h eq) (add 636 (c1053 s h eq) (add 675 (c1055 s h eq) (add 678 (c1056 s h eq) (add 696 (c1058 s h eq) (add 723 (c1059 s h eq) (add 592 (c1065 s h eq) (add 628 (c1092 s h eq) (add 508 (c1 s h) (add 1606 (c787 s h eq) (add 1642 (c788 s h eq) (add 507 (c792 s h eq) (add 687 (c1057 s h eq) (add 1558 (c7 s h) (add 405 (c0 s h) (add 1557 (c444 s h eq) (add 1605 (c853 s h eq) (add 1641 (c725 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1322 : Cut (present s) (2^688 ||| 2^1793) (2^1746 ||| 2^1653) := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1747 (c898 s h eq) (add 1654 (c765 s h eq) (add 1581 (c723 s h eq) (add 1600 (c695 s h eq) (add 1599 (c415 s h eq) (add 1569 (c1261 s h eq) (add 1570 (c1262 s h eq) (add 1582 (c1263 s h eq) (add 1606 (c1273 s h eq) (add 1642 (c1274 s h eq) (add 1605 (c1290 s h eq) (add 1641 (c1291 s h eq) (add 1558 (c7 s h) (add 1557 (c6 s h) (add 0 (c444 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1323 : Cut (present s) (2^724 ||| 2^1793) (2^1606) := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1747 (c898 s h eq) (add 1654 (c765 s h eq) (add 1600 (c695 s h eq) (add 1558 (c1306 s h eq) (add 1570 (c1307 s h eq) (add 1582 (c1308 s h eq) (add 1642 (c1311 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1324 : Cut (present s) (2^939 ||| 2^1793) (2^1746) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1581 (c723 s h eq) (add 1599 (c415 s h eq) (add 1557 (c677 s h eq) (add 1641 (c727 s h eq) (add 1569 (c955 s h eq) (add 1605 (c957 s h eq) (add 1653 (c958 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1325 : Cut (present s) (2^1032 ||| 2^1793) (2^1746 ||| 2^1653) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1581 (c723 s h eq) (add 1599 (c415 s h eq) (add 1557 (c678 s h eq) (add 1641 (c728 s h eq) (add 1569 (c927 s h eq) (add 1605 (c929 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1326 : Cut (present s) (2^891 ||| 2^1605) (2^677 ||| 2^491) := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 497 (c74 s h eq) (add 1037 (c174 s h eq) (add 917 (c146 s h eq) (add 809 (c129 s h eq) (add 938 (c153 s h eq) (add 827 (c133 s h eq) (add 848 (c138 s h eq) (add 2387 (c250 s h eq) (add 854 (c141 s h eq) (add 2393 (c251 s h eq) (add 1013 (c169 s h eq) (add 989 (c162 s h eq) (add 725 (c1030 s h eq) (add 893 (c577 s h eq) (add 857 (c576 s h eq) (add 851 (c575 s h eq) (add 629 (c462 s h eq) (add 941 (c451 s h eq) (add 509 (c348 s h eq) (add 593 (c456 s h eq) (add 1034 (c948 s h eq) (add 689 (c2 s h) (add 803 (c655 s h eq) (add 833 (c656 s h eq) (add 845 (c657 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1327 : Cut (present s) (2^509 ||| 2^891) (2^724 ||| 2^688 ||| 2^592 ||| 2^490) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 628 (c1096 s h eq) (add 508 (c782 s h eq) (add 676 (c1167 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1328 : Cut (present s) (2^508 ||| 2^1793) (2^1582 ||| 2^1570 ||| 2^1558) := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1747 (c898 s h eq) (add 1654 (c765 s h eq) (add 1600 (c695 s h eq) (add 1606 (c787 s h eq) (add 1642 (c788 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1329 : Cut (present s) (2^1793) 169652077520020723842314560464785562889754470636168521369396371401332749086713415969610295780449115056230643663575407767230843485978037042694673571936617047737387830078082244812257770043927959617191202676459729629318350221075286492112823197201055603728303316752196672605084357087194108250672895600342226195654662082219063641147800575340689871569678966114062068070051564995178842484109064223009593564702210803889892042640671685594979621482787310672176368145762042903500848889856 := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 497 (c74 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 490 (c1316 s h eq) (add 417 (c1304 s h eq) (add 1747 (c898 s h eq) (add 1654 (c765 s h eq) (add 1600 (c695 s h eq) (add 639 (c645 s h eq) (add 677 (c566 s h eq) (add 508 (c1328 s h eq) (add 593 (c1315 s h eq) (add 676 (c1 s h) (add 725 (c1116 s h eq) (add 1606 (c1124 s h eq) (add 591 (c1131 s h eq) (add 636 (c1133 s h eq) (add 675 (c1134 s h eq) (add 723 (c1136 s h eq) (add 509 (c2 s h) (add 1642 (c7 s h) (add 507 (c281 s h eq) (add 513 (c282 s h eq) (add 678 (c334 s h eq) (add 696 (c336 s h eq) (add 489 (c1170 s h eq) (add 405 (c993 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1330 : Cut (present s) (2^676 ||| 2^1570 ||| 2^1793) (2^689 ||| 2^687 ||| 2^629 ||| 2^627 ||| 2^531 ||| 2^495 ||| 2^491 ||| 2^459 ||| 2^447) := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 497 (c74 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 725 (c1037 s h eq) (add 405 (c992 s h eq) (add 489 (c977 s h eq) (add 417 (c1304 s h eq) (add 639 (c645 s h eq) (add 677 (c566 s h eq) (add 593 (c1113 s h eq) (add 591 (c1131 s h eq) (add 636 (c1133 s h eq) (add 675 (c1134 s h eq) (add 723 (c1136 s h eq) (add 509 (c2 s h) (add 507 (c281 s h eq) (add 513 (c282 s h eq) (add 678 (c334 s h eq) (add 696 (c336 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1331 : Cut (present s) (2^1793) 169610668667833650942544553169190530387494579868877204756475258045228857875086579729096128398461977364724006446544415921109233243983351284808691862224709976852795406317676856695442893411443962153906177531754855877630285767328102086847770687673598751946033888228632662817277088179727556507772846491722524988011575561699954277190150675257313638204100391162483888955283007539556062650266371498854500426814895016235159090892186999570104731469054817814333859212665348170524427026432 := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 497 (c74 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 490 (c1316 s h eq) (add 417 (c1304 s h eq) (add 639 (c645 s h eq) (add 677 (c566 s h eq) (add 1570 (c1329 s h eq) (add 489 (c977 s h eq) (add 405 (c992 s h eq) (add 725 (c1037 s h eq) (add 676 (c1330 s h eq) (add 508 (c1 s h) (add 509 (c782 s h eq) (add 507 (c792 s h eq) (add 513 (c793 s h eq) (add 696 (c973 s h eq) (add 593 (c2 s h) (add 591 (c966 s h eq) (add 636 (c968 s h eq) (add 675 (c970 s h eq) (add 678 (c971 s h eq) (add 723 (c974 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1332 : Cut (present s) (2^592 ||| 2^1793) (2^1746 ||| 2^1653 ||| 2^1557 ||| 2^689 ||| 2^687 ||| 2^629 ||| 2^627 ||| 2^495 ||| 2^459 ||| 2^447) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1749 (c224 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 497 (c74 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 417 (c1304 s h eq) (add 1581 (c723 s h eq) (add 639 (c645 s h eq) (add 677 (c566 s h eq) (add 1599 (c415 s h eq) (add 593 (c1062 s h eq) (add 725 (c1065 s h eq) (add 405 (c1066 s h eq) (add 1605 (c1070 s h eq) (add 1641 (c1071 s h eq) (add 531 (c1080 s h eq) (add 591 (c1081 s h eq) (add 636 (c1083 s h eq) (add 675 (c1085 s h eq) (add 723 (c1087 s h eq) (add 1569 (c6 s h) (add 491 (c797 s h eq) (add 489 (c975 s h eq) (add 509 (c2 s h) (add 507 (c281 s h eq) (add 513 (c282 s h eq) (add 678 (c334 s h eq) (add 696 (c336 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1333 : Cut (present s) (2^509 ||| 2^591 ||| 2^831 ||| 2^1793) (2^1653 ||| 2^1557 ||| 2^724 ||| 2^592) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 508 (c782 s h eq) (add 1746 (c369 s h eq) (add 688 (c1322 s h eq) (add 628 (c1093 s h eq) (add 1581 (c723 s h eq) (add 1599 (c415 s h eq) (add 1641 (c733 s h eq) (add 676 (c1131 s h eq) (add 490 (c1 s h) (add 1569 (c254 s h eq) (add 1582 (c256 s h eq) (add 1558 (c1316 s h eq) (add 1605 (c6 s h) (add 0 (c275 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1334 : Cut (present s) (2^490 ||| 2^509 ||| 2^831 ||| 2^1793) (2^1653 ||| 2^1557 ||| 2^802) := propagate (add 989 (c162 s h eq) (add 1013 (c169 s h eq) (add 2393 (c251 s h eq) (add 854 (c141 s h eq) (add 2387 (c250 s h eq) (add 848 (c138 s h eq) (add 827 (c133 s h eq) (add 938 (c153 s h eq) (add 809 (c129 s h eq) (add 917 (c146 s h eq) (add 1037 (c174 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1034 (c541 s h eq) (add 803 (c270 s h eq) (add 941 (c447 s h eq) (add 833 (c284 s h eq) (add 857 (c540 s h eq) (add 851 (c271 s h eq) (add 893 (c273 s h eq) (add 845 (c5 s h) (add 826 (c854 s h eq) (add 940 (c378 s h eq) (add 844 (c373 s h eq) (add 916 (c310 s h eq) (add 850 (c291 s h eq) (add 1033 (c381 s h eq) (add 1024 (c380 s h eq) (add 1021 (c379 s h eq) (add 856 (c375 s h eq) (add 832 (c372 s h eq) (add 808 (c371 s h eq) (add 790 (c370 s h eq) (add 1746 (c369 s h eq) (add 1581 (c723 s h eq) (add 874 (c693 s h eq) (add 1599 (c415 s h eq) (add 895 (c323 s h eq) (add 1569 (c254 s h eq) (add 1582 (c256 s h eq) (add 892 (c305 s h eq) (add 1558 (c1316 s h eq) (add 898 (c4 s h) (add 1605 (c275 s h eq) (add 1641 (c341 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1335 : Cut (present s) (2^509 ||| 2^831 ||| 2^1793) (2^1653 ||| 2^1557 ||| 2^802 ||| 2^724 ||| 2^592 ||| 2^447) := propagate (add 1037 (c174 s h eq) (add 917 (c146 s h eq) (add 809 (c129 s h eq) (add 938 (c153 s h eq) (add 827 (c133 s h eq) (add 848 (c138 s h eq) (add 2387 (c250 s h eq) (add 854 (c141 s h eq) (add 2393 (c251 s h eq) (add 1013 (c169 s h eq) (add 989 (c162 s h eq) (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1749 (c224 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 1746 (c369 s h eq) (add 688 (c1322 s h eq) (add 628 (c1093 s h eq) (add 1034 (c541 s h eq) (add 857 (c540 s h eq) (add 941 (c447 s h eq) (add 687 (c391 s h eq) (add 627 (c384 s h eq) (add 1033 (c381 s h eq) (add 1024 (c380 s h eq) (add 1021 (c379 s h eq) (add 495 (c377 s h eq) (add 459 (c376 s h eq) (add 856 (c375 s h eq) (add 832 (c372 s h eq) (add 808 (c371 s h eq) (add 790 (c370 s h eq) (add 833 (c284 s h eq) (add 417 (c1304 s h eq) (add 1581 (c723 s h eq) (add 874 (c693 s h eq) (add 639 (c645 s h eq) (add 1599 (c415 s h eq) (add 895 (c323 s h eq) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 893 (c273 s h eq) (add 507 (c281 s h eq) (add 513 (c282 s h eq) (add 850 (c291 s h eq) (add 916 (c310 s h eq) (add 678 (c334 s h eq) (add 696 (c336 s h eq) (add 508 (c782 s h eq) (add 845 (c5 s h) (add 844 (c373 s h eq) (add 940 (c378 s h eq) (add 826 (c854 s h eq) (add 591 (c1333 s h eq) (add 490 (c1334 s h eq) (add 676 (c1 s h) (add 636 (c1133 s h eq) (add 675 (c1134 s h eq) (add 892 (c1174 s h eq) (add 1605 (c1173 s h eq) (add 723 (c1136 s h eq) (add 898 (c4 s h) (add 1569 (c1239 s h eq) (add 1641 (c6 s h) (add 489 (c1170 s h eq) (add 405 (c725 s h eq) (add 531 (c1172 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1336 : Cut (present s) (2^593 ||| 2^1793) (2^1746 ||| 2^1653 ||| 2^1557 ||| 2^724 ||| 2^687 ||| 2^628 ||| 2^627 ||| 2^592 ||| 2^495 ||| 2^459 ||| 2^447) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1749 (c224 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 688 (c1322 s h eq) (add 417 (c1304 s h eq) (add 1581 (c723 s h eq) (add 639 (c645 s h eq) (add 1599 (c415 s h eq) (add 1605 (c456 s h eq) (add 1641 (c457 s h eq) (add 405 (c962 s h eq) (add 531 (c965 s h eq) (add 591 (c966 s h eq) (add 636 (c968 s h eq) (add 675 (c970 s h eq) (add 678 (c971 s h eq) (add 723 (c974 s h eq) (add 676 (c1113 s h eq) (add 1569 (c6 s h) (add 490 (c254 s h eq) (add 489 (c975 s h eq) (add 508 (c1 s h) (add 507 (c792 s h eq) (add 513 (c793 s h eq) (add 696 (c973 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1337 : Cut (present s) (2^724 ||| 2^1793) 0 := propagate (add 1606 (c1310 s h eq) (add 0 (c1323 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1338 : Cut (present s) (2^689) 0 := propagate (add 1037 (c174 s h eq) (add 917 (c146 s h eq) (add 809 (c129 s h eq) (add 938 (c153 s h eq) (add 827 (c133 s h eq) (add 848 (c138 s h eq) (add 2387 (c250 s h eq) (add 854 (c141 s h eq) (add 2393 (c251 s h eq) (add 1013 (c169 s h eq) (add 989 (c162 s h eq) (add 803 (c655 s h eq) (add 833 (c656 s h eq) (add 845 (c657 s h eq) (add 851 (c658 s h eq) (add 857 (c659 s h eq) (add 893 (c660 s h eq) (add 941 (c661 s h eq) (add 1034 (c662 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1339 : Cut (present s) (2^629 ||| 2^803 ||| 2^1793) (2^688) := propagate (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 508 (c784 s h eq) (add 459 (c589 s h eq) (add 507 (c486 s h eq) (add 724 (c1337 s h eq) (add 417 (c1304 s h eq) (add 639 (c645 s h eq) (add 447 (c471 s h eq) (add 495 (c473 s h eq) (add 531 (c474 s h eq) (add 591 (c475 s h eq) (add 627 (c476 s h eq) (add 636 (c477 s h eq) (add 675 (c479 s h eq) (add 687 (c481 s h eq) (add 696 (c482 s h eq) (add 723 (c483 s h eq) (add 490 (c1317 s h eq) (add 405 (c260 s h eq) (add 489 (c262 s h eq) (add 513 (c266 s h eq) (add 678 (c480 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1340 : Cut (present s) (2^491 ||| 2^592 ||| 2^1793) (2^1746 ||| 2^1653) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1582 (c799 s h eq) (add 1570 (c798 s h eq) (add 1569 (c797 s h eq) (add 1581 (c723 s h eq) (add 1599 (c415 s h eq) (add 1605 (c1070 s h eq) (add 1641 (c1071 s h eq) (add 1558 (c1319 s h eq) (add 1557 (c6 s h) (add 0 (c444 s h eq) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1341 : Cut (present s) (2^833 ||| 2^843 ||| 2^1793) (2^916 ||| 2^898 ||| 2^892 ||| 2^850 ||| 2^826 ||| 2^802) := propagate (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1033 (c314 s h eq) (add 1024 (c313 s h eq) (add 1021 (c312 s h eq) (add 856 (c292 s h eq) (add 832 (c290 s h eq) (add 808 (c289 s h eq) (add 790 (c288 s h eq) (add 874 (c693 s h eq) (add 895 (c323 s h eq) (add 844 (c303 s h eq) (add 940 (c311 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1342 : Cut (present s) (2^508 ||| 2^725 ||| 2^1793) (2^1746 ||| 2^1653) := propagate (add 688 (c1322 s h eq) (add 724 (c1337 s h eq) (add 676 (c1116 s h eq) (add 495 (c1321 s h eq) (add 0 (c1048 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1343 : Cut (present s) (2^593 ||| 2^1793) (2^1746 ||| 2^1653 ||| 2^628 ||| 2^508) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 688 (c1322 s h eq) (add 724 (c1337 s h eq) (add 1581 (c723 s h eq) (add 1599 (c415 s h eq) (add 1605 (c456 s h eq) (add 1641 (c457 s h eq) (add 592 (c1062 s h eq) (add 676 (c1113 s h eq) (add 490 (c1 s h) (add 1569 (c254 s h eq) (add 1582 (c256 s h eq) (add 1558 (c1316 s h eq) (add 1557 (c6 s h) (add 0 (c444 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1344 : Cut (present s) (2^1793) (2^1582 ||| 2^1558 ||| 2^688 ||| 2^629 ||| 2^628 ||| 2^627 ||| 2^593 ||| 2^592 ||| 2^531 ||| 2^508 ||| 2^491 ||| 2^447) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 497 (c74 s h eq) (add 689 (c1338 s h eq) (add 490 (c1316 s h eq) (add 724 (c1337 s h eq) (add 677 (c566 s h eq) (add 676 (c1 s h) (add 725 (c1116 s h eq) (add 687 (c1135 s h eq) (add 509 (c2 s h) (add 459 (c279 s h eq) (add 495 (c1171 s h eq) (add 0 (c1331 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1345 : Cut (present s) (2^592 ||| 2^1793) (2^1746 ||| 2^1653 ||| 2^1557 ||| 2^629 ||| 2^627 ||| 2^593 ||| 2^491 ||| 2^447) := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 497 (c74 s h eq) (add 677 (c566 s h eq) (add 725 (c1065 s h eq) (add 495 (c1079 s h eq) (add 687 (c1086 s h eq) (add 459 (c1332 s h eq) (add 509 (c2 s h) (add 0 (c279 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1346 : Cut (present s) (2^509 ||| 2^1793) (2^1582 ||| 2^1558 ||| 2^688 ||| 2^629 ||| 2^628 ||| 2^627 ||| 2^593 ||| 2^592 ||| 2^508 ||| 2^491 ||| 2^447) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 724 (c1337 s h eq) (add 490 (c1316 s h eq) (add 531 (c1344 s h eq) (add 676 (c1 s h) (add 0 (c1172 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1347 : Cut (present s) (2^509 ||| 2^531) (2^724 ||| 2^688 ||| 2^628 ||| 2^592 ||| 2^508) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 490 (c283 s h eq) (add 676 (c1172 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1348 : Cut (present s) (2^1582) (2^724 ||| 2^688 ||| 2^628 ||| 2^592 ||| 2^508) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 490 (c256 s h eq) (add 676 (c1168 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1349 : Cut (present s) (2^941) (2^677 ||| 2^509 ||| 2^491) := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 497 (c74 s h eq) (add 593 (c453 s h eq) (add 629 (c469 s h eq) (add 725 (c1035 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1350 : Cut (present s) (2^725 ||| 2^1793) (2^1746 ||| 2^1653) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 688 (c1322 s h eq) (add 724 (c1337 s h eq) (add 490 (c253 s h eq) (add 592 (c1065 s h eq) (add 628 (c1092 s h eq) (add 676 (c1116 s h eq) (add 508 (c1342 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1351 : Cut (present s) (2^629) (2^941 ||| 2^845 ||| 2^833 ||| 2^803) := propagate (add 1037 (c174 s h eq) (add 917 (c146 s h eq) (add 809 (c129 s h eq) (add 938 (c153 s h eq) (add 827 (c133 s h eq) (add 848 (c138 s h eq) (add 2387 (c250 s h eq) (add 854 (c141 s h eq) (add 2393 (c251 s h eq) (add 1013 (c169 s h eq) (add 989 (c162 s h eq) (add 851 (c466 s h eq) (add 857 (c467 s h eq) (add 893 (c468 s h eq) (add 1034 (c470 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1352 : Cut (present s) (2^593 ||| 2^1793) (2^1653) := propagate (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 724 (c1337 s h eq) (add 417 (c1304 s h eq) (add 639 (c645 s h eq) (add 1746 (c459 s h eq) (add 405 (c962 s h eq) (add 447 (c963 s h eq) (add 495 (c964 s h eq) (add 531 (c965 s h eq) (add 591 (c966 s h eq) (add 627 (c967 s h eq) (add 636 (c968 s h eq) (add 675 (c970 s h eq) (add 678 (c971 s h eq) (add 687 (c972 s h eq) (add 723 (c974 s h eq) (add 592 (c1062 s h eq) (add 628 (c1089 s h eq) (add 508 (c1343 s h eq) (add 1582 (c786 s h eq) (add 459 (c791 s h eq) (add 507 (c792 s h eq) (add 513 (c793 s h eq) (add 696 (c973 s h eq) (add 1557 (c1336 s h eq) (add 489 (c0 s h) (add 1558 (c444 s h eq) (add 1570 (c977 s h eq) (add 0 (c1328 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1353 : Cut (present s) (2^508 ||| 2^1793) (2^1746 ||| 2^1653 ||| 2^509 ||| 2^491) := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 497 (c74 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 803 (c784 s h eq) (add 801 (c783 s h eq) (add 677 (c566 s h eq) (add 941 (c1349 s h eq) (add 593 (c1352 s h eq) (add 939 (c1324 s h eq) (add 1032 (c1325 s h eq) (add 725 (c1350 s h eq) (add 629 (c2 s h) (add 831 (c460 s h eq) (add 855 (c461 s h eq) (add 891 (c462 s h eq) (add 833 (c465 s h eq) (add 845 (c1351 s h eq) (add 849 (c364 s h eq) (add 843 (c487 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1354 : Cut (present s) (2^1746) 0 := propagate (add 831 (c369 s h eq) (add 0 (c1314 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1355 : Cut (present s) (2^843 ||| 2^845 ||| 2^1793) (2^1024 ||| 2^1021 ||| 2^916 ||| 2^898 ||| 2^892 ||| 2^856 ||| 2^850 ||| 2^826 ||| 2^808 ||| 2^802 ||| 2^790) := propagate (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 874 (c693 s h eq) (add 895 (c323 s h eq) (add 832 (c395 s h eq) (add 844 (c396 s h eq) (add 940 (c400 s h eq) (add 1033 (c403 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1356 : Cut (present s) (2^845 ||| 2^1793) 46223184730147297777489759718162799017111362056902216468413139658838376513120938072261244912464083692684799142098161351300604279713223876112558210078495923090234426648252332226418078606333831864750699250509563256565763752081939704761752805186080159383168546876399043454695551826523688379623808063675111902806016 := propagate (add 1746 (c1354 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 939 (c1324 s h eq) (add 874 (c693 s h eq) (add 895 (c323 s h eq) (add 849 (c364 s h eq) (add 843 (c1355 s h eq) (add 831 (c3 s h) (add 832 (c372 s h eq) (add 1033 (c381 s h eq) (add 844 (c373 s h eq) (add 940 (c378 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1357 : Cut (present s) (2^831) (2^893 ||| 2^857 ||| 2^851 ||| 2^845 ||| 2^803) := propagate (add 1037 (c174 s h eq) (add 917 (c146 s h eq) (add 809 (c129 s h eq) (add 938 (c153 s h eq) (add 827 (c133 s h eq) (add 848 (c138 s h eq) (add 2387 (c250 s h eq) (add 854 (c141 s h eq) (add 2393 (c251 s h eq) (add 1013 (c169 s h eq) (add 989 (c162 s h eq) (add 833 (c284 s h eq) (add 941 (c447 s h eq) (add 1034 (c541 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1358 : Cut (present s) (2^491 ||| 2^1034 ||| 2^1558) (2^1032 ||| 2^939 ||| 2^891 ||| 2^855 ||| 2^831 ||| 2^801) := propagate (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 849 (c931 s h eq) (add 843 (c949 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1359 : Cut (present s) (2^833 ||| 2^1793) 46223184730147297777489759718162799017111362056902216468413153978290335750601540281653211749883329053554385227424426072025455435245226552564637882720628835404422141328006941726278115804764210401439049473022584038855574008519093694367803938586710898872556669396403159327319289791800491748415615743068665139953664 := propagate (add 1746 (c1354 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 939 (c1324 s h eq) (add 874 (c693 s h eq) (add 895 (c323 s h eq) (add 832 (c290 s h eq) (add 1033 (c314 s h eq) (add 843 (c1341 s h eq) (add 849 (c3 s h) (add 844 (c704 s h eq) (add 940 (c842 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1360 : Cut (present s) (2^508 ||| 2^1793) (2^1653) := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1037 (c174 s h eq) (add 917 (c146 s h eq) (add 809 (c129 s h eq) (add 938 (c153 s h eq) (add 827 (c133 s h eq) (add 848 (c138 s h eq) (add 2387 (c250 s h eq) (add 854 (c141 s h eq) (add 2393 (c251 s h eq) (add 1013 (c169 s h eq) (add 989 (c162 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 1032 (c1325 s h eq) (add 939 (c1324 s h eq) (add 1747 (c898 s h eq) (add 1654 (c765 s h eq) (add 1581 (c723 s h eq) (add 1600 (c695 s h eq) (add 1599 (c415 s h eq) (add 509 (c782 s h eq) (add 801 (c783 s h eq) (add 803 (c784 s h eq) (add 851 (c785 s h eq) (add 1582 (c786 s h eq) (add 1606 (c787 s h eq) (add 1642 (c788 s h eq) (add 808 (c789 s h eq) (add 892 (c810 s h eq) (add 916 (c811 s h eq) (add 856 (c863 s h eq) (add 850 (c983 s h eq) (add 491 (c1353 s h eq) (add 857 (c795 s h eq) (add 893 (c796 s h eq) (add 1569 (c797 s h eq) (add 1570 (c798 s h eq) (add 802 (c818 s h eq) (add 891 (c851 s h eq) (add 898 (c832 s h eq) (add 1558 (c7 s h) (add 1557 (c444 s h eq) (add 1605 (c853 s h eq) (add 1641 (c6 s h) (add 790 (c338 s h eq) (add 855 (c874 s h eq) (add 826 (c875 s h eq) (add 1021 (c876 s h eq) (add 1024 (c877 s h eq) (add 845 (c1356 s h eq) (add 831 (c1357 s h eq) (add 1034 (c1358 s h eq) (add 833 (c1359 s h eq) (add 941 (c5 s h) (add 849 (c449 s h eq) (add 843 (c448 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1361 : Cut (present s) (2^491 ||| 2^1793) (2^1653) := propagate (add 1746 (c1354 s h eq) (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 1037 (c174 s h eq) (add 917 (c146 s h eq) (add 809 (c129 s h eq) (add 938 (c153 s h eq) (add 827 (c133 s h eq) (add 848 (c138 s h eq) (add 2387 (c250 s h eq) (add 854 (c141 s h eq) (add 2393 (c251 s h eq) (add 1013 (c169 s h eq) (add 989 (c162 s h eq) (add 508 (c1360 s h eq) (add 1032 (c1325 s h eq) (add 688 (c1322 s h eq) (add 939 (c1324 s h eq) (add 724 (c1337 s h eq) (add 490 (c252 s h eq) (add 851 (c794 s h eq) (add 857 (c795 s h eq) (add 893 (c796 s h eq) (add 405 (c802 s h eq) (add 489 (c804 s h eq) (add 513 (c806 s h eq) (add 678 (c859 s h eq) (add 696 (c860 s h eq) (add 676 (c1320 s h eq) (add 592 (c1340 s h eq) (add 628 (c1 s h) (add 831 (c1093 s h eq) (add 833 (c1094 s h eq) (add 855 (c1095 s h eq) (add 891 (c1096 s h eq) (add 941 (c1099 s h eq) (add 1034 (c1100 s h eq) (add 459 (c1102 s h eq) (add 531 (c1104 s h eq) (add 507 (c1318 s h eq) (add 801 (c484 s h eq) (add 849 (c485 s h eq) (add 803 (c486 s h eq) (add 843 (c3 s h) (add 845 (c5 s h) (add 0 (c1112 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1362 : Cut (present s) (2^843 ||| 2^845 ||| 2^1793) (2^1653) := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 497 (c74 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 850 (c374 s h eq) (add 491 (c1361 s h eq) (add 725 (c1350 s h eq) (add 593 (c1352 s h eq) (add 1747 (c898 s h eq) (add 1654 (c765 s h eq) (add 1581 (c723 s h eq) (add 1600 (c695 s h eq) (add 874 (c693 s h eq) (add 677 (c566 s h eq) (add 1599 (c415 s h eq) (add 895 (c323 s h eq) (add 802 (c393 s h eq) (add 1021 (c401 s h eq) (add 629 (c487 s h eq) (add 832 (c395 s h eq) (add 844 (c396 s h eq) (add 856 (c397 s h eq) (add 898 (c399 s h eq) (add 940 (c400 s h eq) (add 1024 (c402 s h eq) (add 1033 (c403 s h eq) (add 826 (c862 s h eq) (add 892 (c1164 s h eq) (add 808 (c394 s h eq) (add 509 (c2 s h) (add 916 (c310 s h eq) (add 1606 (c1088 s h eq) (add 1569 (c1245 s h eq) (add 1570 (c1246 s h eq) (add 790 (c4 s h) (add 1641 (c338 s h eq) (add 1605 (c407 s h eq) (add 1582 (c925 s h eq) (add 1642 (c926 s h eq) (add 1557 (c6 s h) (add 1558 (c7 s h) (add 0 (c444 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1363 : Cut (present s) (2^891 ||| 2^1793) (2^1653) := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 497 (c74 s h eq) (add 1746 (c1354 s h eq) (add 689 (c1338 s h eq) (add 491 (c1361 s h eq) (add 725 (c1350 s h eq) (add 688 (c1322 s h eq) (add 593 (c1352 s h eq) (add 724 (c1337 s h eq) (add 677 (c566 s h eq) (add 459 (c426 s h eq) (add 495 (c427 s h eq) (add 629 (c462 s h eq) (add 1570 (c846 s h eq) (add 509 (c2 s h) (add 490 (c360 s h eq) (add 592 (c1327 s h eq) (add 447 (c1067 s h eq) (add 627 (c1082 s h eq) (add 687 (c1086 s h eq) (add 1557 (c1332 s h eq) (add 1558 (c444 s h eq) (add 1582 (c826 s h eq) (add 0 (c1319 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1364 : Cut (present s) (2^801 ||| 2^1793) (2^1653) := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 497 (c74 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 491 (c1361 s h eq) (add 508 (c1360 s h eq) (add 725 (c1350 s h eq) (add 688 (c1322 s h eq) (add 593 (c1352 s h eq) (add 724 (c1337 s h eq) (add 1581 (c723 s h eq) (add 677 (c566 s h eq) (add 1599 (c415 s h eq) (add 509 (c267 s h eq) (add 1569 (c524 s h eq) (add 1605 (c526 s h eq) (add 1641 (c527 s h eq) (add 629 (c2 s h) (add 1557 (c6 s h) (add 490 (c1317 s h eq) (add 1558 (c444 s h eq) (add 1582 (c826 s h eq) (add 0 (c1316 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1365 : Cut (present s) (2^831 ||| 2^1793) (2^1653 ||| 2^1582 ||| 2^1558) := propagate (add 497 (c74 s h eq) (add 605 (c95 s h eq) (add 722 (c123 s h eq) (add 1746 (c1354 s h eq) (add 587 (c90 s h eq) (add 701 (c116 s h eq) (add 698 (c113 s h eq) (add 689 (c1338 s h eq) (add 2225 (c247 s h eq) (add 686 (c111 s h eq) (add 683 (c108 s h eq) (add 2219 (c246 s h eq) (add 680 (c105 s h eq) (add 533 (c81 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 677 (c566 s h eq) (add 725 (c1350 s h eq) (add 593 (c1352 s h eq) (add 491 (c1361 s h eq) (add 629 (c460 s h eq) (add 509 (c2 s h) (add 696 (c336 s h eq) (add 678 (c334 s h eq) (add 513 (c282 s h eq) (add 507 (c281 s h eq) (add 447 (c1237 s h eq) (add 628 (c1093 s h eq) (add 687 (c391 s h eq) (add 627 (c384 s h eq) (add 495 (c377 s h eq) (add 459 (c376 s h eq) (add 508 (c1360 s h eq) (add 688 (c1322 s h eq) (add 417 (c1304 s h eq) (add 639 (c645 s h eq) (add 592 (c1346 s h eq) (add 405 (c1066 s h eq) (add 531 (c1080 s h eq) (add 591 (c1081 s h eq) (add 636 (c1083 s h eq) (add 675 (c1085 s h eq) (add 723 (c1087 s h eq) (add 1570 (c1319 s h eq) (add 489 (c0 s h) (add 0 (c977 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1366 : Cut (present s) (2^831 ||| 2^1558 ||| 2^1793) (2^1653) := propagate (add 497 (c74 s h eq) (add 605 (c95 s h eq) (add 722 (c123 s h eq) (add 587 (c90 s h eq) (add 701 (c116 s h eq) (add 698 (c113 s h eq) (add 689 (c1338 s h eq) (add 2225 (c247 s h eq) (add 686 (c111 s h eq) (add 683 (c108 s h eq) (add 2219 (c246 s h eq) (add 680 (c105 s h eq) (add 533 (c81 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 677 (c566 s h eq) (add 725 (c1350 s h eq) (add 593 (c1352 s h eq) (add 491 (c1361 s h eq) (add 629 (c460 s h eq) (add 509 (c2 s h) (add 447 (c1237 s h eq) (add 627 (c384 s h eq) (add 724 (c1337 s h eq) (add 1581 (c723 s h eq) (add 1599 (c415 s h eq) (add 1557 (c444 s h eq) (add 1605 (c275 s h eq) (add 592 (c1345 s h eq) (add 802 (c1335 s h eq) (add 1641 (c339 s h eq) (add 1569 (c812 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1367 : Cut (present s) (2^831 ||| 2^1793) (2^1653) := propagate (add 1746 (c1354 s h eq) (add 491 (c1361 s h eq) (add 508 (c1360 s h eq) (add 688 (c1322 s h eq) (add 593 (c1352 s h eq) (add 724 (c1337 s h eq) (add 627 (c384 s h eq) (add 629 (c460 s h eq) (add 628 (c1093 s h eq) (add 447 (c1237 s h eq) (add 1558 (c1366 s h eq) (add 1582 (c1365 s h eq) (add 1557 (c826 s h eq) (add 592 (c1348 s h eq) (add 0 (c1345 s h eq) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1368 : Cut (present s) (2^845 ||| 2^1793) (2^1653) := propagate (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 497 (c74 s h eq) (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 1746 (c1354 s h eq) (add 689 (c1338 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 831 (c1367 s h eq) (add 801 (c1364 s h eq) (add 891 (c1363 s h eq) (add 491 (c1361 s h eq) (add 508 (c1360 s h eq) (add 725 (c1350 s h eq) (add 1032 (c1325 s h eq) (add 688 (c1322 s h eq) (add 593 (c1352 s h eq) (add 939 (c1324 s h eq) (add 724 (c1337 s h eq) (add 417 (c1304 s h eq) (add 639 (c645 s h eq) (add 677 (c566 s h eq) (add 849 (c364 s h eq) (add 843 (c1362 s h eq) (add 855 (c3 s h) (add 629 (c461 s h eq) (add 459 (c586 s h eq) (add 628 (c1095 s h eq) (add 676 (c1187 s h eq) (add 490 (c365 s h eq) (add 509 (c2 s h) (add 592 (c1 s h) (add 507 (c281 s h eq) (add 513 (c282 s h eq) (add 678 (c334 s h eq) (add 696 (c336 s h eq) (add 405 (c1066 s h eq) (add 447 (c1067 s h eq) (add 495 (c1079 s h eq) (add 531 (c1080 s h eq) (add 591 (c1081 s h eq) (add 627 (c1082 s h eq) (add 636 (c1083 s h eq) (add 675 (c1085 s h eq) (add 687 (c1086 s h eq) (add 723 (c1087 s h eq) (add 1557 (c1332 s h eq) (add 489 (c0 s h) (add 1558 (c444 s h eq) (add 1582 (c826 s h eq) (add 1570 (c977 s h eq) (add 0 (c1319 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1369 : Cut (present s) (2^855) (2^845 ||| 2^725 ||| 2^677 ||| 2^593 ||| 2^491) := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 497 (c74 s h eq) (add 1037 (c174 s h eq) (add 917 (c146 s h eq) (add 809 (c129 s h eq) (add 938 (c153 s h eq) (add 827 (c133 s h eq) (add 848 (c138 s h eq) (add 2387 (c250 s h eq) (add 854 (c141 s h eq) (add 2393 (c251 s h eq) (add 1013 (c169 s h eq) (add 989 (c162 s h eq) (add 833 (c285 s h eq) (add 941 (c450 s h eq) (add 629 (c461 s h eq) (add 509 (c2 s h) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 1034 (c274 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1370 : Cut (present s) (2^833 ||| 2^1793) (2^1653 ||| 2^1582 ||| 2^1558 ||| 2^629 ||| 2^495) := propagate (add 497 (c74 s h eq) (add 605 (c95 s h eq) (add 722 (c123 s h eq) (add 1746 (c1354 s h eq) (add 587 (c90 s h eq) (add 701 (c116 s h eq) (add 698 (c113 s h eq) (add 689 (c1338 s h eq) (add 2225 (c247 s h eq) (add 686 (c111 s h eq) (add 683 (c108 s h eq) (add 2219 (c246 s h eq) (add 680 (c105 s h eq) (add 533 (c81 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 447 (c1178 s h eq) (add 628 (c1094 s h eq) (add 627 (c300 s h eq) (add 677 (c566 s h eq) (add 725 (c1350 s h eq) (add 593 (c1352 s h eq) (add 491 (c1361 s h eq) (add 509 (c2 s h) (add 696 (c336 s h eq) (add 678 (c334 s h eq) (add 513 (c282 s h eq) (add 507 (c281 s h eq) (add 459 (c279 s h eq) (add 508 (c1360 s h eq) (add 688 (c1322 s h eq) (add 417 (c1304 s h eq) (add 639 (c645 s h eq) (add 592 (c1346 s h eq) (add 405 (c1066 s h eq) (add 531 (c1080 s h eq) (add 591 (c1081 s h eq) (add 636 (c1083 s h eq) (add 675 (c1085 s h eq) (add 687 (c1086 s h eq) (add 723 (c1087 s h eq) (add 1570 (c1319 s h eq) (add 489 (c0 s h) (add 0 (c977 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1371 : Cut (present s) (2^405 ||| 2^1793) (2^1653 ||| 2^1605 ||| 2^1557) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1581 (c723 s h eq) (add 1599 (c415 s h eq) (add 1641 (c725 s h eq) (add 1569 (c987 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1372 : Cut (present s) (2^591 ||| 2^1793) (2^1653 ||| 2^1605 ||| 2^1557 ||| 2^628 ||| 2^592) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 508 (c1360 s h eq) (add 688 (c1322 s h eq) (add 724 (c1337 s h eq) (add 1581 (c723 s h eq) (add 1599 (c415 s h eq) (add 1641 (c733 s h eq) (add 676 (c1131 s h eq) (add 1569 (c6 s h) (add 490 (c1 s h) (add 0 (c254 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1373 : Cut (present s) (2^490 ||| 2^509 ||| 2^833 ||| 2^843 ||| 2^1558 ||| 2^1793) (2^1653) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1605 (c275 s h eq) (add 1557 (c444 s h eq) (add 826 (c808 s h eq) (add 940 (c311 s h eq) (add 844 (c303 s h eq) (add 1033 (c314 s h eq) (add 1024 (c313 s h eq) (add 1021 (c312 s h eq) (add 856 (c292 s h eq) (add 832 (c290 s h eq) (add 808 (c289 s h eq) (add 790 (c288 s h eq) (add 916 (c310 s h eq) (add 850 (c291 s h eq) (add 1581 (c723 s h eq) (add 874 (c693 s h eq) (add 1599 (c415 s h eq) (add 895 (c323 s h eq) (add 1569 (c254 s h eq) (add 892 (c305 s h eq) (add 1641 (c6 s h) (add 802 (c339 s h eq) (add 898 (c341 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1374 : Cut (present s) (2^833 ||| 2^843 ||| 2^1558 ||| 2^1793) (2^1653 ||| 2^629) := propagate (add 497 (c74 s h eq) (add 605 (c95 s h eq) (add 722 (c123 s h eq) (add 587 (c90 s h eq) (add 701 (c116 s h eq) (add 698 (c113 s h eq) (add 689 (c1338 s h eq) (add 2225 (c247 s h eq) (add 686 (c111 s h eq) (add 683 (c108 s h eq) (add 2219 (c246 s h eq) (add 680 (c105 s h eq) (add 533 (c81 s h eq) (add 1746 (c1354 s h eq) (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 495 (c306 s h eq) (add 447 (c1178 s h eq) (add 628 (c1094 s h eq) (add 627 (c300 s h eq) (add 677 (c566 s h eq) (add 725 (c1350 s h eq) (add 593 (c1352 s h eq) (add 491 (c1361 s h eq) (add 509 (c2 s h) (add 696 (c336 s h eq) (add 678 (c334 s h eq) (add 513 (c282 s h eq) (add 507 (c281 s h eq) (add 459 (c279 s h eq) (add 508 (c1360 s h eq) (add 688 (c1322 s h eq) (add 724 (c1337 s h eq) (add 417 (c1304 s h eq) (add 639 (c645 s h eq) (add 1557 (c444 s h eq) (add 1605 (c275 s h eq) (add 592 (c1345 s h eq) (add 531 (c1347 s h eq) (add 405 (c1371 s h eq) (add 591 (c1372 s h eq) (add 490 (c1373 s h eq) (add 676 (c1 s h) (add 636 (c1133 s h eq) (add 675 (c1134 s h eq) (add 723 (c1136 s h eq) (add 489 (c1170 s h eq) (add 687 (c0 s h) (add 0 (c1135 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1375 : Cut (present s) (2^833 ||| 2^1582 ||| 2^1793) (2^1653 ||| 2^629) := propagate (add 1746 (c1354 s h eq) (add 447 (c1178 s h eq) (add 628 (c1094 s h eq) (add 627 (c300 s h eq) (add 491 (c1361 s h eq) (add 508 (c1360 s h eq) (add 688 (c1322 s h eq) (add 593 (c1352 s h eq) (add 724 (c1337 s h eq) (add 1557 (c826 s h eq) (add 592 (c1348 s h eq) (add 0 (c1345 s h eq) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1376 : Cut (present s) (2^509 ||| 2^833 ||| 2^849 ||| 2^1793) 0 := propagate (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1033 (c314 s h eq) (add 1024 (c313 s h eq) (add 1021 (c312 s h eq) (add 856 (c292 s h eq) (add 832 (c290 s h eq) (add 808 (c289 s h eq) (add 790 (c288 s h eq) (add 916 (c310 s h eq) (add 850 (c291 s h eq) (add 874 (c693 s h eq) (add 895 (c323 s h eq) (add 802 (c701 s h eq) (add 844 (c704 s h eq) (add 826 (c835 s h eq) (add 892 (c839 s h eq) (add 898 (c841 s h eq) (add 940 (c842 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1377 : Cut (present s) (2^833 ||| 2^1793) (2^1653 ||| 2^629) := propagate (add 497 (c74 s h eq) (add 605 (c95 s h eq) (add 722 (c123 s h eq) (add 1746 (c1354 s h eq) (add 587 (c90 s h eq) (add 701 (c116 s h eq) (add 698 (c113 s h eq) (add 689 (c1338 s h eq) (add 2225 (c247 s h eq) (add 686 (c111 s h eq) (add 683 (c108 s h eq) (add 2219 (c246 s h eq) (add 680 (c105 s h eq) (add 533 (c81 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 677 (c566 s h eq) (add 725 (c1350 s h eq) (add 593 (c1352 s h eq) (add 491 (c1361 s h eq) (add 509 (c2 s h) (add 845 (c1368 s h eq) (add 855 (c1369 s h eq) (add 831 (c1367 s h eq) (add 801 (c1364 s h eq) (add 891 (c1363 s h eq) (add 1032 (c1325 s h eq) (add 939 (c1324 s h eq) (add 1582 (c1375 s h eq) (add 849 (c1376 s h eq) (add 843 (c3 s h) (add 495 (c306 s h eq) (add 1558 (c1374 s h eq) (add 0 (c1370 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1378 : Cut (present s) (2^1793) (2^1653 ||| 2^629) := propagate (add 1746 (c1354 s h eq) (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 497 (c74 s h eq) (add 1037 (c174 s h eq) (add 917 (c146 s h eq) (add 809 (c129 s h eq) (add 938 (c153 s h eq) (add 827 (c133 s h eq) (add 848 (c138 s h eq) (add 2387 (c250 s h eq) (add 854 (c141 s h eq) (add 2393 (c251 s h eq) (add 1013 (c169 s h eq) (add 989 (c162 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 677 (c566 s h eq) (add 593 (c1352 s h eq) (add 725 (c1350 s h eq) (add 491 (c1361 s h eq) (add 845 (c1368 s h eq) (add 855 (c1369 s h eq) (add 831 (c1367 s h eq) (add 801 (c1364 s h eq) (add 891 (c1363 s h eq) (add 508 (c1360 s h eq) (add 1032 (c1325 s h eq) (add 688 (c1322 s h eq) (add 939 (c1324 s h eq) (add 724 (c1337 s h eq) (add 1747 (c898 s h eq) (add 1654 (c765 s h eq) (add 1600 (c695 s h eq) (add 874 (c693 s h eq) (add 895 (c323 s h eq) (add 509 (c2 s h) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 1034 (c274 s h eq) (add 850 (c291 s h eq) (add 916 (c310 s h eq) (add 1606 (c1088 s h eq) (add 833 (c1377 s h eq) (add 941 (c5 s h) (add 849 (c449 s h eq) (add 802 (c573 s h eq) (add 1570 (c901 s h eq) (add 1582 (c902 s h eq) (add 832 (c914 s h eq) (add 856 (c915 s h eq) (add 892 (c917 s h eq) (add 898 (c919 s h eq) (add 940 (c920 s h eq) (add 1021 (c921 s h eq) (add 1024 (c922 s h eq) (add 592 (c1068 s h eq) (add 628 (c1099 s h eq) (add 843 (c3 s h) (add 1558 (c448 s h eq) (add 844 (c651 s h eq) (add 826 (c913 s h eq) (add 1033 (c923 s h eq) (add 490 (c1316 s h eq) (add 1642 (c7 s h) (add 676 (c1 s h) (add 790 (c926 s h eq) (add 808 (c1118 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1379 : Cut (present s) (2^1793) (2^1653) := propagate (add 1746 (c1354 s h eq) (add 688 (c1322 s h eq) (add 845 (c1368 s h eq) (add 629 (c1378 s h eq) (add 833 (c465 s h eq) (add 941 (c469 s h eq) (add 803 (c1339 s h eq) (add 0 (c1351 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1380 : Cut (present s) (2^1793) 0 := propagate (add 1746 (c1354 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 939 (c1324 s h eq) (add 1653 (c1379 s h eq) (add 843 (c301 s h eq) (add 849 (c345 s h eq) (add 891 (c350 s h eq) (add 831 (c368 s h eq) (add 801 (c528 s h eq) (add 1032 (c930 s h eq) (add 855 (c1161 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1381 : Cut (present s) (2^629 ||| 2^803) 0 := propagate (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 724 (c1305 s h eq) (add 688 (c1257 s h eq) (add 723 (c483 s h eq) (add 696 (c482 s h eq) (add 687 (c481 s h eq) (add 675 (c479 s h eq) (add 639 (c478 s h eq) (add 636 (c477 s h eq) (add 627 (c476 s h eq) (add 591 (c475 s h eq) (add 531 (c474 s h eq) (add 495 (c473 s h eq) (add 459 (c472 s h eq) (add 447 (c471 s h eq) (add 507 (c486 s h eq) (add 508 (c784 s h eq) (add 417 (c1293 s h eq) (add 490 (c1317 s h eq) (add 405 (c260 s h eq) (add 489 (c262 s h eq) (add 513 (c266 s h eq) (add 678 (c480 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1382 : Cut (present s) (2^629) 0 := propagate (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 831 (c460 s h eq) (add 855 (c461 s h eq) (add 891 (c462 s h eq) (add 939 (c463 s h eq) (add 1032 (c464 s h eq) (add 833 (c465 s h eq) (add 941 (c469 s h eq) (add 447 (c471 s h eq) (add 459 (c472 s h eq) (add 495 (c473 s h eq) (add 531 (c474 s h eq) (add 591 (c475 s h eq) (add 627 (c476 s h eq) (add 636 (c477 s h eq) (add 639 (c478 s h eq) (add 675 (c479 s h eq) (add 687 (c481 s h eq) (add 696 (c482 s h eq) (add 723 (c483 s h eq) (add 688 (c1257 s h eq) (add 724 (c1305 s h eq) (add 803 (c1381 s h eq) (add 845 (c1351 s h eq) (add 849 (c364 s h eq) (add 843 (c487 s h eq) (add 801 (c3 s h) (add 507 (c484 s h eq) (add 508 (c783 s h eq) (add 417 (c1292 s h eq) (add 490 (c1317 s h eq) (add 405 (c260 s h eq) (add 489 (c262 s h eq) (add 513 (c266 s h eq) (add 678 (c480 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1383 : Cut (present s) (2^490 ||| 2^591) (2^1653) := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1747 (c259 s h eq) (add 1642 (c258 s h eq) (add 1606 (c257 s h eq) (add 1582 (c256 s h eq) (add 1570 (c255 s h eq) (add 1569 (c254 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 1599 (c330 s h eq) (add 677 (c511 s h eq) (add 1600 (c679 s h eq) (add 1641 (c733 s h eq) (add 1654 (c750 s h eq) (add 593 (c966 s h eq) (add 1558 (c7 s h) (add 509 (c2 s h) (add 1581 (c263 s h eq) (add 1557 (c320 s h eq) (add 1605 (c275 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1384 : Cut (present s) (2^509 ||| 2^891) (2^1790 ||| 2^1748 ||| 2^1664 ||| 2^1655 ||| 2^1649 ||| 2^1613 ||| 2^1607 ||| 2^1601 ||| 2^1595 ||| 2^1559) := propagate (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1643 (c297 s h eq) (add 1583 (c277 s h eq) (add 1577 (c276 s h eq) (add 1571 (c353 s h eq) (add 1661 (c356 s h eq) (add 1667 (c358 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1385 : Cut (present s) (2^509 ||| 2^845 ||| 2^1558 ||| 2^1599) (2^1664 ||| 2^855) := propagate (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1655 (c445 s h eq) (add 1607 (c295 s h eq) (add 1032 (c269 s h eq) (add 939 (c268 s h eq) (add 1643 (c297 s h eq) (add 1583 (c277 s h eq) (add 1577 (c276 s h eq) (add 801 (c267 s h eq) (add 1649 (c385 s h eq) (add 849 (c364 s h eq) (add 1559 (c326 s h eq) (add 831 (c367 s h eq) (add 1595 (c408 s h eq) (add 1601 (c409 s h eq) (add 1613 (c411 s h eq) (add 1748 (c413 s h eq) (add 1790 (c414 s h eq) (add 891 (c1384 s h eq) (add 843 (c3 s h) (add 1667 (c1254 s h eq) (add 1661 (c412 s h eq) (add 1571 (c404 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1386 : Cut (present s) (2^490 ||| 2^636 ||| 2^843 ||| 2^845 ||| 2^1641) 0 := propagate (add 497 (c74 s h eq) (add 629 (c1382 s h eq) (add 605 (c95 s h eq) (add 722 (c123 s h eq) (add 587 (c90 s h eq) (add 701 (c116 s h eq) (add 698 (c113 s h eq) (add 689 (c1338 s h eq) (add 2225 (c247 s h eq) (add 686 (c111 s h eq) (add 683 (c108 s h eq) (add 2219 (c246 s h eq) (add 680 (c105 s h eq) (add 533 (c81 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 677 (c513 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 593 (c968 s h eq) (add 509 (c2 s h) (add 1024 (c730 s h eq) (add 898 (c341 s h eq) (add 1021 (c729 s h eq) (add 874 (c340 s h eq) (add 802 (c339 s h eq) (add 790 (c338 s h eq) (add 916 (c310 s h eq) (add 895 (c389 s h eq) (add 856 (c432 s h eq) (add 892 (c305 s h eq) (add 826 (c264 s h eq) (add 850 (c374 s h eq) (add 832 (c395 s h eq) (add 844 (c396 s h eq) (add 940 (c400 s h eq) (add 1033 (c403 s h eq) (add 808 (c394 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1387 : Cut (present s) (2^490 ||| 2^636 ||| 2^845 ||| 2^1558 ||| 2^1641) 0 := propagate (add 497 (c74 s h eq) (add 629 (c1382 s h eq) (add 605 (c95 s h eq) (add 722 (c123 s h eq) (add 587 (c90 s h eq) (add 701 (c116 s h eq) (add 698 (c113 s h eq) (add 689 (c1338 s h eq) (add 2225 (c247 s h eq) (add 686 (c111 s h eq) (add 683 (c108 s h eq) (add 2219 (c246 s h eq) (add 680 (c105 s h eq) (add 533 (c81 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1032 (c269 s h eq) (add 939 (c268 s h eq) (add 677 (c513 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 593 (c968 s h eq) (add 509 (c2 s h) (add 916 (c310 s h eq) (add 801 (c267 s h eq) (add 895 (c389 s h eq) (add 856 (c432 s h eq) (add 855 (c365 s h eq) (add 892 (c305 s h eq) (add 826 (c264 s h eq) (add 850 (c374 s h eq) (add 849 (c364 s h eq) (add 790 (c338 s h eq) (add 802 (c339 s h eq) (add 874 (c340 s h eq) (add 891 (c349 s h eq) (add 1021 (c729 s h eq) (add 898 (c341 s h eq) (add 1024 (c730 s h eq) (add 843 (c1386 s h eq) (add 831 (c3 s h) (add 808 (c371 s h eq) (add 832 (c372 s h eq) (add 1033 (c381 s h eq) (add 844 (c373 s h eq) (add 940 (c378 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1388 : Cut (present s) (2^509 ||| 2^891) (2^1790 ||| 2^1748 ||| 2^1664 ||| 2^1655 ||| 2^1649 ||| 2^1607 ||| 2^1601 ||| 2^1595 ||| 2^1559) := propagate (add 1613 (c355 s h eq) (add 0 (c1384 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1389 : Cut (present s) (2^490 ||| 2^636 ||| 2^831 ||| 2^845 ||| 2^1558) 0 := propagate (add 1650 (c204 s h eq) (add 1647 (c202 s h eq) (add 2037 (c244 s h eq) (add 1749 (c224 s h eq) (add 2133 (c245 s h eq) (add 1746 (c1354 s h eq) (add 1743 (c221 s h eq) (add 1737 (c218 s h eq) (add 1602 (c195 s h eq) (add 1593 (c193 s h eq) (add 1578 (c190 s h eq) (add 1575 (c188 s h eq) (add 497 (c74 s h eq) (add 629 (c1382 s h eq) (add 605 (c95 s h eq) (add 722 (c123 s h eq) (add 587 (c90 s h eq) (add 701 (c116 s h eq) (add 698 (c113 s h eq) (add 689 (c1338 s h eq) (add 2225 (c247 s h eq) (add 686 (c111 s h eq) (add 683 (c108 s h eq) (add 2219 (c246 s h eq) (add 680 (c105 s h eq) (add 533 (c81 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1581 (c263 s h eq) (add 677 (c513 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 593 (c968 s h eq) (add 509 (c2 s h) (add 1605 (c275 s h eq) (add 855 (c365 s h eq) (add 1664 (c419 s h eq) (add 1599 (c1385 s h eq) (add 1569 (c254 s h eq) (add 1653 (c885 s h eq) (add 1641 (c1387 s h eq) (add 1557 (c6 s h) (add 802 (c307 s h eq) (add 898 (c309 s h eq) (add 874 (c308 s h eq) (add 790 (c405 s h eq) (add 940 (c548 s h eq) (add 916 (c310 s h eq) (add 895 (c389 s h eq) (add 856 (c432 s h eq) (add 892 (c305 s h eq) (add 826 (c264 s h eq) (add 850 (c374 s h eq) (add 808 (c371 s h eq) (add 832 (c372 s h eq) (add 1021 (c379 s h eq) (add 1024 (c380 s h eq) (add 1033 (c381 s h eq) (add 844 (c373 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1390 : Cut (present s) (2^490 ||| 2^636 ||| 2^845 ||| 2^1558) 0 := propagate (add 497 (c74 s h eq) (add 629 (c1382 s h eq) (add 605 (c95 s h eq) (add 722 (c123 s h eq) (add 587 (c90 s h eq) (add 701 (c116 s h eq) (add 698 (c113 s h eq) (add 689 (c1338 s h eq) (add 2225 (c247 s h eq) (add 686 (c111 s h eq) (add 683 (c108 s h eq) (add 2219 (c246 s h eq) (add 680 (c105 s h eq) (add 533 (c81 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 677 (c513 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 593 (c968 s h eq) (add 509 (c2 s h) (add 916 (c310 s h eq) (add 801 (c267 s h eq) (add 1664 (c419 s h eq) (add 895 (c389 s h eq) (add 856 (c432 s h eq) (add 855 (c365 s h eq) (add 892 (c305 s h eq) (add 826 (c264 s h eq) (add 1569 (c254 s h eq) (add 1653 (c885 s h eq) (add 1649 (c385 s h eq) (add 850 (c374 s h eq) (add 849 (c364 s h eq) (add 1581 (c263 s h eq) (add 939 (c268 s h eq) (add 1032 (c269 s h eq) (add 1605 (c275 s h eq) (add 1607 (c295 s h eq) (add 1655 (c445 s h eq) (add 1599 (c1385 s h eq) (add 1641 (c1387 s h eq) (add 1557 (c6 s h) (add 940 (c548 s h eq) (add 1559 (c315 s h eq) (add 790 (c405 s h eq) (add 874 (c308 s h eq) (add 898 (c309 s h eq) (add 802 (c307 s h eq) (add 1790 (c443 s h eq) (add 1748 (c442 s h eq) (add 1601 (c382 s h eq) (add 1595 (c440 s h eq) (add 891 (c1388 s h eq) (add 831 (c1389 s h eq) (add 843 (c3 s h) (add 1021 (c401 s h eq) (add 832 (c395 s h eq) (add 844 (c396 s h eq) (add 1024 (c402 s h eq) (add 1033 (c403 s h eq) (add 808 (c394 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1391 : Cut (present s) (2^490 ||| 2^636 ||| 2^843 ||| 2^845) 0 := propagate (add 497 (c74 s h eq) (add 629 (c1382 s h eq) (add 605 (c95 s h eq) (add 722 (c123 s h eq) (add 587 (c90 s h eq) (add 701 (c116 s h eq) (add 698 (c113 s h eq) (add 689 (c1338 s h eq) (add 686 (c111 s h eq) (add 683 (c108 s h eq) (add 680 (c105 s h eq) (add 533 (c81 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1558 (c1390 s h eq) (add 677 (c513 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 593 (c968 s h eq) (add 509 (c2 s h) (add 1643 (c297 s h eq) (add 1583 (c277 s h eq) (add 1577 (c276 s h eq) (add 1664 (c419 s h eq) (add 1747 (c259 s h eq) (add 1642 (c258 s h eq) (add 1606 (c257 s h eq) (add 1582 (c256 s h eq) (add 1570 (c255 s h eq) (add 1569 (c254 s h eq) (add 1653 (c885 s h eq) (add 1649 (c385 s h eq) (add 1654 (c878 s h eq) (add 1655 (c689 s h eq) (add 1667 (c1254 s h eq) (add 1661 (c412 s h eq) (add 1571 (c404 s h eq) (add 1641 (c1386 s h eq) (add 1600 (c7 s h) (add 1599 (c664 s h eq) (add 1605 (c665 s h eq) (add 1595 (c672 s h eq) (add 1601 (c673 s h eq) (add 1607 (c674 s h eq) (add 1613 (c675 s h eq) (add 1748 (c691 s h eq) (add 1790 (c694 s h eq) (add 1559 (c8 s h) (add 1581 (c362 s h eq) (add 1557 (c670 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1392 : Cut (present s) (2^490 ||| 2^636 ||| 2^845 ||| 2^1641) 0 := propagate (add 497 (c74 s h eq) (add 629 (c1382 s h eq) (add 605 (c95 s h eq) (add 722 (c123 s h eq) (add 587 (c90 s h eq) (add 701 (c116 s h eq) (add 698 (c113 s h eq) (add 689 (c1338 s h eq) (add 2225 (c247 s h eq) (add 686 (c111 s h eq) (add 683 (c108 s h eq) (add 2219 (c246 s h eq) (add 680 (c105 s h eq) (add 533 (c81 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 843 (c1391 s h eq) (add 1558 (c1390 s h eq) (add 677 (c513 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 593 (c968 s h eq) (add 509 (c2 s h) (add 801 (c267 s h eq) (add 855 (c365 s h eq) (add 1747 (c259 s h eq) (add 1642 (c258 s h eq) (add 1606 (c257 s h eq) (add 1582 (c256 s h eq) (add 1570 (c255 s h eq) (add 849 (c364 s h eq) (add 939 (c727 s h eq) (add 1032 (c728 s h eq) (add 1654 (c741 s h eq) (add 891 (c424 s h eq) (add 1600 (c7 s h) (add 831 (c3 s h) (add 0 (c686 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1393 : Cut (present s) (2^490 ||| 2^1581) (2^1664 ||| 2^1649 ||| 2^1643 ||| 2^1583 ||| 2^1577 ||| 2^1558) := propagate (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1747 (c259 s h eq) (add 1642 (c258 s h eq) (add 1606 (c257 s h eq) (add 1582 (c256 s h eq) (add 1570 (c255 s h eq) (add 1559 (c362 s h eq) (add 1571 (c711 s h eq) (add 1595 (c714 s h eq) (add 1607 (c715 s h eq) (add 1613 (c716 s h eq) (add 1655 (c718 s h eq) (add 1661 (c719 s h eq) (add 1667 (c720 s h eq) (add 1748 (c721 s h eq) (add 1790 (c722 s h eq) (add 1654 (c738 s h eq) (add 1601 (c8 s h) (add 1600 (c7 s h) (add 0 (c673 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1394 : Cut (present s) (2^490 ||| 2^1605) (2^1558) := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1747 (c259 s h eq) (add 1642 (c258 s h eq) (add 1606 (c257 s h eq) (add 1582 (c256 s h eq) (add 1570 (c255 s h eq) (add 1600 (c665 s h eq) (add 1654 (c740 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1395 : Cut (present s) (2^490 ||| 2^1599) (2^1558) := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1747 (c259 s h eq) (add 1642 (c258 s h eq) (add 1606 (c257 s h eq) (add 1582 (c256 s h eq) (add 1570 (c255 s h eq) (add 1600 (c664 s h eq) (add 1654 (c739 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1396 : Cut (present s) (2^490 ||| 2^636 ||| 2^845) 0 := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 855 (c365 s h eq) (add 1747 (c259 s h eq) (add 1642 (c258 s h eq) (add 1606 (c257 s h eq) (add 1582 (c256 s h eq) (add 1570 (c255 s h eq) (add 1569 (c254 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 1653 (c885 s h eq) (add 1649 (c385 s h eq) (add 849 (c364 s h eq) (add 1664 (c419 s h eq) (add 677 (c513 s h eq) (add 593 (c968 s h eq) (add 509 (c2 s h) (add 801 (c267 s h eq) (add 1577 (c276 s h eq) (add 1583 (c277 s h eq) (add 1643 (c297 s h eq) (add 1558 (c1390 s h eq) (add 843 (c1391 s h eq) (add 1641 (c1392 s h eq) (add 1581 (c1393 s h eq) (add 1605 (c1394 s h eq) (add 1599 (c1395 s h eq) (add 1557 (c6 s h) (add 939 (c677 s h eq) (add 1032 (c678 s h eq) (add 1655 (c684 s h eq) (add 1654 (c753 s h eq) (add 1600 (c7 s h) (add 1595 (c672 s h eq) (add 1601 (c673 s h eq) (add 1607 (c674 s h eq) (add 831 (c686 s h eq) (add 1748 (c691 s h eq) (add 1790 (c694 s h eq) (add 1559 (c670 s h eq) (add 891 (c3 s h) (add 0 (c1388 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1397 : Cut (present s) (2^509 ||| 2^845) 69773777906978958822287934461590917552516370878428543049497112366039677407241655100527740288898586433559453946660055654318531500848141299632527832289696927239464610801289827789538074621132505397819601797052373785598328451548542495284784010522665915206455850121600491631000350442733128489570140306309383578610424336386109765085141841405172613059952684922325039370469289340405106224286474194765114984317462964801894531767378008401629391451604583227796689045699589381262731510925822688971939585205086275539228694981287048151602610439477788672 := propagate (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1649 (c385 s h eq) (add 849 (c364 s h eq) (add 801 (c267 s h eq) (add 1643 (c297 s h eq) (add 891 (c1388 s h eq) (add 843 (c3 s h) (add 1667 (c1254 s h eq) (add 1661 (c412 s h eq) (add 1571 (c404 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1398 : Cut (present s) (2^490 ||| 2^639 ||| 2^843 ||| 2^845) (2^1033 ||| 2^1021 ||| 2^940 ||| 2^916 ||| 2^898 ||| 2^874 ||| 2^832 ||| 2^808 ||| 2^790) := propagate (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1024 (c649 s h eq) (add 895 (c390 s h eq) (add 856 (c432 s h eq) (add 892 (c305 s h eq) (add 826 (c264 s h eq) (add 850 (c374 s h eq) (add 802 (c393 s h eq) (add 844 (c396 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1399 : Cut (present s) (2^844 ||| 2^845) (2^1032 ||| 2^939 ||| 2^855 ||| 2^843 ||| 2^831) := propagate (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 849 (c364 s h eq) (add 891 (c430 s h eq) (add 801 (c705 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1400 : Cut (present s) (2^490 ||| 2^639 ||| 2^845 ||| 2^1557) (2^1558) := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 593 (c969 s h eq) (add 1024 (c649 s h eq) (add 1664 (c420 s h eq) (add 895 (c390 s h eq) (add 856 (c432 s h eq) (add 855 (c365 s h eq) (add 892 (c305 s h eq) (add 826 (c264 s h eq) (add 1747 (c259 s h eq) (add 1642 (c258 s h eq) (add 1606 (c257 s h eq) (add 1582 (c256 s h eq) (add 1570 (c255 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 850 (c374 s h eq) (add 849 (c364 s h eq) (add 1583 (c317 s h eq) (add 939 (c677 s h eq) (add 1032 (c678 s h eq) (add 1655 (c684 s h eq) (add 1654 (c753 s h eq) (add 1600 (c7 s h) (add 790 (c667 s h eq) (add 808 (c668 s h eq) (add 832 (c669 s h eq) (add 1577 (c671 s h eq) (add 1595 (c672 s h eq) (add 1601 (c673 s h eq) (add 1607 (c674 s h eq) (add 1613 (c675 s h eq) (add 940 (c680 s h eq) (add 831 (c687 s h eq) (add 1033 (c688 s h eq) (add 1748 (c691 s h eq) (add 1790 (c694 s h eq) (add 916 (c698 s h eq) (add 898 (c708 s h eq) (add 1021 (c709 s h eq) (add 1559 (c670 s h eq) (add 509 (c1397 s h eq) (add 677 (c2 s h) (add 874 (c501 s h eq) (add 843 (c1398 s h eq) (add 844 (c1399 s h eq) (add 802 (c4 s h) (add 891 (c425 s h eq) (add 801 (c531 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1401 : Cut (present s) (2^802 ||| 2^845) (2^1032 ||| 2^855 ||| 2^843 ||| 2^831) := propagate (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 849 (c364 s h eq) (add 891 (c425 s h eq) (add 801 (c531 s h eq) (add 939 (c702 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1402 : Cut (present s) (2^939) (2^1653 ||| 2^1605 ||| 2^1599 ||| 2^1569 ||| 2^1557) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1641 (c727 s h eq) (add 1581 (c873 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1403 : Cut (present s) (2^490 ||| 2^639 ||| 2^845 ||| 2^1600) (2^1558 ||| 2^843) := propagate (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 1032 (c872 s h eq) (add 1021 (c709 s h eq) (add 898 (c708 s h eq) (add 916 (c698 s h eq) (add 1033 (c688 s h eq) (add 831 (c687 s h eq) (add 940 (c680 s h eq) (add 832 (c669 s h eq) (add 808 (c668 s h eq) (add 790 (c667 s h eq) (add 1653 (c885 s h eq) (add 1569 (c254 s h eq) (add 1605 (c1394 s h eq) (add 1599 (c1395 s h eq) (add 1557 (c1400 s h eq) (add 939 (c1402 s h eq) (add 1024 (c649 s h eq) (add 895 (c390 s h eq) (add 856 (c432 s h eq) (add 855 (c365 s h eq) (add 892 (c305 s h eq) (add 826 (c264 s h eq) (add 850 (c374 s h eq) (add 849 (c364 s h eq) (add 802 (c1401 s h eq) (add 844 (c1399 s h eq) (add 874 (c4 s h) (add 1641 (c340 s h eq) (add 891 (c433 s h eq) (add 1581 (c6 s h) (add 801 (c3 s h) (add 0 (c525 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1404 : Cut (present s) (2^490 ||| 2^1581) (2^1664 ||| 2^1649 ||| 2^1558) := propagate (add 1577 (c712 s h eq) (add 1583 (c713 s h eq) (add 1643 (c717 s h eq) (add 0 (c1393 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1405 : Cut (present s) (2^490 ||| 2^639 ||| 2^845) (2^1558) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 593 (c969 s h eq) (add 1664 (c420 s h eq) (add 1747 (c259 s h eq) (add 1642 (c258 s h eq) (add 1606 (c257 s h eq) (add 1582 (c256 s h eq) (add 1570 (c255 s h eq) (add 1569 (c254 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 1653 (c885 s h eq) (add 1649 (c385 s h eq) (add 1605 (c1394 s h eq) (add 1599 (c1395 s h eq) (add 1557 (c1400 s h eq) (add 1581 (c1404 s h eq) (add 1641 (c6 s h) (add 790 (c338 s h eq) (add 874 (c340 s h eq) (add 677 (c495 s h eq) (add 1654 (c741 s h eq) (add 898 (c341 s h eq) (add 509 (c2 s h) (add 1600 (c7 s h) (add 916 (c310 s h eq) (add 1021 (c729 s h eq) (add 808 (c668 s h eq) (add 832 (c669 s h eq) (add 940 (c680 s h eq) (add 1033 (c688 s h eq) (add 843 (c1403 s h eq) (add 0 (c1398 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1406 : Cut (present s) (2^490 ||| 2^639 ||| 2^843 ||| 2^845 ||| 2^1641) 0 := propagate (add 497 (c74 s h eq) (add 629 (c1382 s h eq) (add 605 (c95 s h eq) (add 722 (c123 s h eq) (add 587 (c90 s h eq) (add 701 (c116 s h eq) (add 698 (c113 s h eq) (add 689 (c1338 s h eq) (add 2225 (c247 s h eq) (add 686 (c111 s h eq) (add 683 (c108 s h eq) (add 2219 (c246 s h eq) (add 680 (c105 s h eq) (add 533 (c81 s h eq) (add 593 (c969 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 677 (c495 s h eq) (add 509 (c2 s h) (add 1021 (c729 s h eq) (add 898 (c341 s h eq) (add 874 (c340 s h eq) (add 790 (c338 s h eq) (add 1558 (c1405 s h eq) (add 916 (c547 s h eq) (add 832 (c395 s h eq) (add 940 (c400 s h eq) (add 1033 (c403 s h eq) (add 808 (c394 s h eq) (add 0 (c1398 s h eq) (nil (present s)))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1407 : Cut (present s) (2^490 ||| 2^639 ||| 2^845 ||| 2^1641) 0 := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1558 (c1405 s h eq) (add 916 (c547 s h eq) (add 1032 (c269 s h eq) (add 939 (c268 s h eq) (add 593 (c969 s h eq) (add 1024 (c649 s h eq) (add 895 (c390 s h eq) (add 856 (c432 s h eq) (add 855 (c365 s h eq) (add 892 (c305 s h eq) (add 826 (c264 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 850 (c374 s h eq) (add 849 (c364 s h eq) (add 790 (c338 s h eq) (add 802 (c339 s h eq) (add 874 (c340 s h eq) (add 677 (c495 s h eq) (add 801 (c527 s h eq) (add 898 (c341 s h eq) (add 509 (c2 s h) (add 1021 (c729 s h eq) (add 891 (c424 s h eq) (add 843 (c1406 s h eq) (add 831 (c3 s h) (add 808 (c371 s h eq) (add 832 (c372 s h eq) (add 1033 (c381 s h eq) (add 844 (c373 s h eq) (add 940 (c378 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1408 : Cut (present s) (2^490 ||| 2^1558 ||| 2^1605) (2^593) := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 677 (c494 s h eq) (add 509 (c275 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1409 : Cut (present s) (2^490 ||| 2^639 ||| 2^845 ||| 2^1599) (2^843) := propagate (add 497 (c74 s h eq) (add 629 (c1382 s h eq) (add 605 (c95 s h eq) (add 722 (c123 s h eq) (add 587 (c90 s h eq) (add 701 (c116 s h eq) (add 698 (c113 s h eq) (add 689 (c1338 s h eq) (add 686 (c111 s h eq) (add 683 (c108 s h eq) (add 680 (c105 s h eq) (add 533 (c81 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 593 (c969 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 855 (c365 s h eq) (add 1664 (c420 s h eq) (add 1558 (c1405 s h eq) (add 509 (c1385 s h eq) (add 677 (c2 s h) (add 874 (c501 s h eq) (add 1643 (c506 s h eq) (add 790 (c496 s h eq) (add 832 (c640 s h eq) (add 1577 (c866 s h eq) (add 1021 (c648 s h eq) (add 898 (c647 s h eq) (add 1790 (c414 s h eq) (add 1748 (c413 s h eq) (add 1613 (c411 s h eq) (add 1607 (c410 s h eq) (add 1601 (c409 s h eq) (add 1595 (c408 s h eq) (add 831 (c367 s h eq) (add 1559 (c326 s h eq) (add 1033 (c325 s h eq) (add 808 (c324 s h eq) (add 1655 (c445 s h eq) (add 916 (c547 s h eq) (add 1032 (c269 s h eq) (add 939 (c268 s h eq) (add 1583 (c265 s h eq) (add 1024 (c649 s h eq) (add 895 (c390 s h eq) (add 856 (c432 s h eq) (add 892 (c305 s h eq) (add 826 (c264 s h eq) (add 1649 (c385 s h eq) (add 850 (c374 s h eq) (add 849 (c364 s h eq) (add 802 (c1401 s h eq) (add 844 (c1399 s h eq) (add 940 (c4 s h) (add 891 (c438 s h eq) (add 1571 (c1165 s h eq) (add 801 (c3 s h) (add 1661 (c537 s h eq) (add 1667 (c539 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1410 : Cut (present s) (2^490 ||| 2^639 ||| 2^845 ||| 2^1599) 0 := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 1558 (c1405 s h eq) (add 916 (c547 s h eq) (add 593 (c969 s h eq) (add 1664 (c420 s h eq) (add 855 (c365 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 808 (c324 s h eq) (add 1033 (c325 s h eq) (add 898 (c647 s h eq) (add 1021 (c648 s h eq) (add 509 (c1385 s h eq) (add 832 (c640 s h eq) (add 677 (c2 s h) (add 790 (c496 s h eq) (add 874 (c501 s h eq) (add 843 (c1409 s h eq) (add 940 (c400 s h eq) (add 0 (c1398 s h eq) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1411 : Cut (present s) (2^490 ||| 2^639 ||| 2^843 ||| 2^845) 0 := propagate (add 1650 (c204 s h eq) (add 1647 (c202 s h eq) (add 2037 (c244 s h eq) (add 1749 (c224 s h eq) (add 2133 (c245 s h eq) (add 1746 (c1354 s h eq) (add 1743 (c221 s h eq) (add 1737 (c218 s h eq) (add 1602 (c195 s h eq) (add 1593 (c193 s h eq) (add 1578 (c190 s h eq) (add 1575 (c188 s h eq) (add 1558 (c1405 s h eq) (add 593 (c969 s h eq) (add 1605 (c1408 s h eq) (add 1581 (c263 s h eq) (add 1641 (c1407 s h eq) (add 1569 (c254 s h eq) (add 1653 (c885 s h eq) (add 1599 (c1410 s h eq) (add 1557 (c6 s h) (add 898 (c309 s h eq) (add 874 (c308 s h eq) (add 790 (c405 s h eq) (add 940 (c548 s h eq) (add 916 (c547 s h eq) (add 1021 (c401 s h eq) (add 832 (c395 s h eq) (add 1033 (c403 s h eq) (add 808 (c394 s h eq) (add 0 (c1398 s h eq) (nil (present s))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1412 : Cut (present s) (2^844 ||| 2^845) (2^1032 ||| 2^939 ||| 2^855 ||| 2^843) := propagate (add 831 (c373 s h eq) (add 0 (c1399 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1413 : Cut (present s) (2^639 ||| 2^891) 69773777906978958822287934461590917558257704023200862200244892807277388502704883105471192862248334851887763042550946914514863342814389297131028317916193607975096037341065680701788029864358785770982800335560118458414046678665378462869128718559834072405392746739351181414695260141417185747417399368261055253123188120749912874161709256602300702437461366917243564248612138603710242970492855273384632572769151023817636110926736230820427091756184930365454599115321167774114282527923659151013909395858842848635421405947050907260886371355968143360 := propagate (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1664 (c420 s h eq) (add 1613 (c355 s h eq) (add 1661 (c653 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1414 : Cut (present s) (2^490 ||| 2^639 ||| 2^845) 0 := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 856 (c432 s h eq) (add 855 (c365 s h eq) (add 892 (c305 s h eq) (add 826 (c264 s h eq) (add 1569 (c254 s h eq) (add 1653 (c885 s h eq) (add 1649 (c385 s h eq) (add 850 (c374 s h eq) (add 849 (c364 s h eq) (add 895 (c390 s h eq) (add 1024 (c649 s h eq) (add 593 (c969 s h eq) (add 1558 (c1405 s h eq) (add 1581 (c263 s h eq) (add 1583 (c265 s h eq) (add 939 (c268 s h eq) (add 1032 (c269 s h eq) (add 916 (c547 s h eq) (add 1655 (c445 s h eq) (add 1641 (c1407 s h eq) (add 1605 (c1408 s h eq) (add 1599 (c1410 s h eq) (add 1557 (c6 s h) (add 940 (c548 s h eq) (add 1643 (c561 s h eq) (add 1667 (c565 s h eq) (add 1577 (c857 s h eq) (add 801 (c523 s h eq) (add 1559 (c315 s h eq) (add 790 (c405 s h eq) (add 874 (c308 s h eq) (add 898 (c309 s h eq) (add 802 (c307 s h eq) (add 1790 (c443 s h eq) (add 1748 (c442 s h eq) (add 1607 (c318 s h eq) (add 1601 (c382 s h eq) (add 1595 (c440 s h eq) (add 1571 (c316 s h eq) (add 843 (c1411 s h eq) (add 844 (c1412 s h eq) (add 891 (c1413 s h eq) (add 831 (c3 s h) (add 832 (c372 s h eq) (add 1033 (c381 s h eq) (add 1021 (c379 s h eq) (add 808 (c371 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1415 : Cut (present s) (2^490 ||| 2^675) 0 := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 509 (c333 s h eq) (add 677 (c514 s h eq) (add 593 (c970 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1416 : Cut (present s) (2^490 ||| 2^723) 0 := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 677 (c518 s h eq) (add 593 (c974 s h eq) (add 509 (c392 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1417 : Cut (present s) (2^490 ||| 2^593) (2^1653) := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1747 (c259 s h eq) (add 1642 (c258 s h eq) (add 1606 (c257 s h eq) (add 1582 (c256 s h eq) (add 1570 (c255 s h eq) (add 1569 (c254 s h eq) (add 1599 (c455 s h eq) (add 1605 (c456 s h eq) (add 1641 (c457 s h eq) (add 1600 (c663 s h eq) (add 1654 (c734 s h eq) (add 1558 (c7 s h) (add 1581 (c263 s h eq) (add 1557 (c454 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1418 : Cut (present s) (2^509) 44125218105459415701517776728894565958041773636660971729210319204437468621599550435809438662895832025750409104191185275769422871726487137595609057774807896357112552221215112838723570122395200669986827616848696561369088 := propagate (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 507 (c281 s h eq) (add 696 (c336 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1419 : Cut (present s) (2^490) (2^687 ||| 2^639 ||| 2^636 ||| 2^627 ||| 2^593 ||| 2^591 ||| 2^531 ||| 2^495 ||| 2^459 ||| 2^447) := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 723 (c1416 s h eq) (add 675 (c1415 s h eq) (add 678 (c480 s h eq) (add 513 (c266 s h eq) (add 489 (c262 s h eq) (add 417 (c261 s h eq) (add 405 (c260 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 509 (c1418 s h eq) (add 677 (c2 s h) (add 696 (c517 s h eq) (add 507 (c509 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1420 : Cut (present s) (2^490 ||| 2^531) (2^593) := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 509 (c283 s h eq) (add 677 (c510 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1421 : Cut (present s) (2^490 ||| 2^687) (2^593) := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 509 (c335 s h eq) (add 677 (c516 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1422 : Cut (present s) (2^459 ||| 2^845) (2^855) := propagate (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 849 (c364 s h eq) (add 831 (c376 s h eq) (add 891 (c426 s h eq) (add 801 (c585 s h eq) (add 939 (c587 s h eq) (add 1032 (c588 s h eq) (add 843 (c590 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1423 : Cut (present s) (2^490 ||| 2^509 ||| 2^845 ||| 2^891 ||| 2^1558) (2^1605) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1607 (c354 s h eq) (add 1790 (c359 s h eq) (add 1664 (c357 s h eq) (add 1641 (c424 s h eq) (add 855 (c365 s h eq) (add 1569 (c254 s h eq) (add 1653 (c885 s h eq) (add 1649 (c385 s h eq) (add 1581 (c263 s h eq) (add 1655 (c445 s h eq) (add 1599 (c1385 s h eq) (add 1557 (c6 s h) (add 1559 (c315 s h eq) (add 1748 (c442 s h eq) (add 1601 (c382 s h eq) (add 1595 (c440 s h eq) (add 0 (c1388 s h eq) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1424 : Cut (present s) (2^490 ||| 2^627 ||| 2^845 ||| 2^891) 0 := propagate (add 497 (c74 s h eq) (add 629 (c1382 s h eq) (add 605 (c95 s h eq) (add 722 (c123 s h eq) (add 587 (c90 s h eq) (add 701 (c116 s h eq) (add 698 (c113 s h eq) (add 689 (c1338 s h eq) (add 686 (c111 s h eq) (add 683 (c108 s h eq) (add 680 (c105 s h eq) (add 533 (c81 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1653 (c885 s h eq) (add 593 (c1417 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 677 (c512 s h eq) (add 509 (c2 s h) (add 1643 (c297 s h eq) (add 1583 (c277 s h eq) (add 1577 (c276 s h eq) (add 1654 (c751 s h eq) (add 1747 (c259 s h eq) (add 1642 (c258 s h eq) (add 1606 (c257 s h eq) (add 1582 (c256 s h eq) (add 1570 (c255 s h eq) (add 1569 (c254 s h eq) (add 1649 (c385 s h eq) (add 1571 (c353 s h eq) (add 1613 (c355 s h eq) (add 1605 (c1326 s h eq) (add 1641 (c424 s h eq) (add 1661 (c356 s h eq) (add 1664 (c357 s h eq) (add 1667 (c358 s h eq) (add 1790 (c359 s h eq) (add 1607 (c354 s h eq) (add 1558 (c1423 s h eq) (add 1599 (c1395 s h eq) (add 1581 (c1404 s h eq) (add 1600 (c7 s h) (add 1557 (c6 s h) (add 1595 (c672 s h eq) (add 1601 (c673 s h eq) (add 1655 (c676 s h eq) (add 1748 (c691 s h eq) (add 1559 (c670 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1425 : Cut (present s) (2^939) (2^1653 ||| 2^1569) := propagate (add 1557 (c677 s h eq) (add 1599 (c956 s h eq) (add 1605 (c957 s h eq) (add 0 (c1402 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1426 : Cut (present s) (2^490 ||| 2^627 ||| 2^845) 0 := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1653 (c885 s h eq) (add 1569 (c254 s h eq) (add 939 (c1425 s h eq) (add 593 (c1417 s h eq) (add 855 (c365 s h eq) (add 1747 (c259 s h eq) (add 1642 (c258 s h eq) (add 1606 (c257 s h eq) (add 1582 (c256 s h eq) (add 1570 (c255 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 849 (c364 s h eq) (add 831 (c384 s h eq) (add 677 (c512 s h eq) (add 843 (c690 s h eq) (add 1654 (c751 s h eq) (add 509 (c2 s h) (add 801 (c267 s h eq) (add 891 (c1424 s h eq) (add 1032 (c3 s h) (add 1558 (c269 s h eq) (add 1600 (c872 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1427 : Cut (present s) (2^490 ||| 2^1032) 0 := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1747 (c259 s h eq) (add 1642 (c258 s h eq) (add 1606 (c257 s h eq) (add 1582 (c256 s h eq) (add 1570 (c255 s h eq) (add 1558 (c269 s h eq) (add 1654 (c749 s h eq) (add 1600 (c872 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1428 : Cut (present s) (2^845 ||| 2^1654) (2^1605 ||| 2^1599 ||| 2^1581 ||| 2^1569) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1653 (c885 s h eq) (add 1641 (c741 s h eq) (add 1557 (c753 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1429 : Cut (present s) (2^490 ||| 2^874) (2^939 ||| 2^855 ||| 2^849 ||| 2^843 ||| 2^831 ||| 2^593) := propagate (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 1032 (c1427 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 891 (c433 s h eq) (add 677 (c501 s h eq) (add 801 (c3 s h) (add 509 (c2 s h) (add 0 (c267 s h eq) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1430 : Cut (present s) (2^447 ||| 2^490 ||| 2^801 ||| 2^1024) (2^1653) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1654 (c735 s h eq) (add 1641 (c527 s h eq) (add 1605 (c526 s h eq) (add 1581 (c521 s h eq) (add 1747 (c259 s h eq) (add 1642 (c258 s h eq) (add 1606 (c257 s h eq) (add 1582 (c256 s h eq) (add 1570 (c255 s h eq) (add 1569 (c254 s h eq) (add 1599 (c571 s h eq) (add 1600 (c700 s h eq) (add 1557 (c6 s h) (add 1558 (c7 s h) (add 0 (c523 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1431 : Cut (present s) (2^447 ||| 2^490 ||| 2^801 ||| 2^832) (2^1653) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1654 (c735 s h eq) (add 1641 (c527 s h eq) (add 1605 (c526 s h eq) (add 1581 (c521 s h eq) (add 1747 (c259 s h eq) (add 1642 (c258 s h eq) (add 1606 (c257 s h eq) (add 1582 (c256 s h eq) (add 1570 (c255 s h eq) (add 1569 (c254 s h eq) (add 1599 (c535 s h eq) (add 1600 (c669 s h eq) (add 1557 (c6 s h) (add 1558 (c7 s h) (add 0 (c523 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1432 : Cut (present s) (2^447 ||| 2^490 ||| 2^801 ||| 2^845 ||| 2^1558) 0 := propagate (add 497 (c74 s h eq) (add 629 (c1382 s h eq) (add 605 (c95 s h eq) (add 722 (c123 s h eq) (add 587 (c90 s h eq) (add 701 (c116 s h eq) (add 698 (c113 s h eq) (add 689 (c1338 s h eq) (add 686 (c111 s h eq) (add 683 (c108 s h eq) (add 680 (c105 s h eq) (add 533 (c81 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1653 (c885 s h eq) (add 593 (c1417 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 509 (c267 s h eq) (add 677 (c2 s h) (add 1643 (c506 s h eq) (add 1595 (c503 s h eq) (add 1613 (c766 s h eq) (add 1661 (c537 s h eq) (add 1655 (c536 s h eq) (add 1577 (c534 s h eq) (add 1571 (c533 s h eq) (add 1641 (c527 s h eq) (add 1605 (c526 s h eq) (add 1581 (c521 s h eq) (add 1664 (c418 s h eq) (add 1569 (c254 s h eq) (add 1649 (c385 s h eq) (add 1583 (c265 s h eq) (add 1607 (c504 s h eq) (add 1667 (c539 s h eq) (add 1559 (c532 s h eq) (add 1557 (c523 s h eq) (add 1599 (c6 s h) (add 1601 (c409 s h eq) (add 1748 (c413 s h eq) (add 1790 (c414 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1433 : Cut (present s) (2^447 ||| 2^490 ||| 2^801 ||| 2^845) (2^874 ||| 2^844 ||| 2^802) := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 895 (c388 s h eq) (add 1653 (c885 s h eq) (add 593 (c1417 s h eq) (add 856 (c432 s h eq) (add 892 (c305 s h eq) (add 826 (c264 s h eq) (add 1747 (c259 s h eq) (add 1642 (c258 s h eq) (add 1606 (c257 s h eq) (add 1582 (c256 s h eq) (add 1570 (c255 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 850 (c374 s h eq) (add 509 (c267 s h eq) (add 790 (c530 s h eq) (add 1654 (c735 s h eq) (add 677 (c2 s h) (add 808 (c497 s h eq) (add 1024 (c1430 s h eq) (add 832 (c1431 s h eq) (add 1558 (c1432 s h eq) (add 1600 (c7 s h) (add 940 (c680 s h eq) (add 1033 (c688 s h eq) (add 1021 (c699 s h eq) (add 898 (c697 s h eq) (add 916 (c4 s h) (add 0 (c698 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1434 : Cut (present s) (2^447 ||| 2^1600) (2^1033 ||| 2^940 ||| 2^916 ||| 2^898 ||| 2^892 ||| 2^874 ||| 2^856 ||| 2^850 ||| 2^844 ||| 2^826 ||| 2^808 ||| 2^802) := propagate (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 895 (c388 s h eq) (add 790 (c667 s h eq) (add 832 (c669 s h eq) (add 1021 (c699 s h eq) (add 1024 (c700 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1435 : Cut (present s) (2^490 ||| 2^845) (2^1605 ||| 2^1600 ||| 2^1581 ||| 2^1558) := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1747 (c259 s h eq) (add 1642 (c258 s h eq) (add 1606 (c257 s h eq) (add 1582 (c256 s h eq) (add 1570 (c255 s h eq) (add 1569 (c254 s h eq) (add 1599 (c1395 s h eq) (add 1654 (c7 s h) (add 0 (c1428 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1436 : Cut (present s) (2^845 ||| 2^1654) (2^1605 ||| 2^1581 ||| 2^1569) := propagate (add 1599 (c739 s h eq) (add 0 (c1428 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1437 : Cut (present s) (2^1557 ||| 2^1558) (2^1664 ||| 2^1661 ||| 2^1655 ||| 2^1649 ||| 2^1643 ||| 2^1613 ||| 2^1607 ||| 2^1595 ||| 2^1577 ||| 2^1571) := propagate (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1583 (c265 s h eq) (add 1667 (c565 s h eq) (add 1559 (c315 s h eq) (add 1790 (c443 s h eq) (add 1748 (c442 s h eq) (add 1601 (c382 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1438 : Cut (present s) (2^447 ||| 2^490 ||| 2^845) (2^843 ||| 2^831) := propagate (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 855 (c365 s h eq) (add 1653 (c885 s h eq) (add 1569 (c254 s h eq) (add 939 (c1425 s h eq) (add 1032 (c1427 s h eq) (add 844 (c1412 s h eq) (add 1581 (c521 s h eq) (add 1664 (c418 s h eq) (add 895 (c388 s h eq) (add 593 (c1417 s h eq) (add 856 (c432 s h eq) (add 892 (c305 s h eq) (add 826 (c264 s h eq) (add 725 (c253 s h eq) (add 491 (c252 s h eq) (add 1649 (c385 s h eq) (add 850 (c374 s h eq) (add 849 (c364 s h eq) (add 802 (c1401 s h eq) (add 874 (c1429 s h eq) (add 801 (c1433 s h eq) (add 891 (c3 s h) (add 1571 (c353 s h eq) (add 1613 (c355 s h eq) (add 898 (c436 s h eq) (add 916 (c437 s h eq) (add 940 (c438 s h eq) (add 808 (c429 s h eq) (add 1033 (c439 s h eq) (add 1605 (c578 s h eq) (add 1607 (c580 s h eq) (add 1661 (c581 s h eq) (add 1600 (c1434 s h eq) (add 1558 (c1435 s h eq) (add 1655 (c445 s h eq) (add 509 (c1423 s h eq) (add 677 (c2 s h) (add 790 (c496 s h eq) (add 1577 (c502 s h eq) (add 1595 (c503 s h eq) (add 1643 (c506 s h eq) (add 1641 (c495 s h eq) (add 1557 (c1437 s h eq) (add 1599 (c6 s h) (add 1021 (c570 s h eq) (add 832 (c535 s h eq) (add 1024 (c571 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1439 : Cut (present s) (2^447 ||| 2^490 ||| 2^845) (2^843) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1581 (c521 s h eq) (add 895 (c388 s h eq) (add 1032 (c1427 s h eq) (add 1653 (c885 s h eq) (add 1569 (c254 s h eq) (add 939 (c1425 s h eq) (add 856 (c432 s h eq) (add 855 (c365 s h eq) (add 892 (c305 s h eq) (add 826 (c264 s h eq) (add 850 (c374 s h eq) (add 844 (c1412 s h eq) (add 831 (c1438 s h eq) (add 1599 (c367 s h eq) (add 790 (c370 s h eq) (add 808 (c371 s h eq) (add 832 (c372 s h eq) (add 1021 (c379 s h eq) (add 1024 (c380 s h eq) (add 1033 (c381 s h eq) (add 940 (c378 s h eq) (add 1605 (c543 s h eq) (add 1600 (c685 s h eq) (add 1558 (c1435 s h eq) (add 916 (c547 s h eq) (add 1557 (c383 s h eq) (add 1641 (c6 s h) (add 802 (c339 s h eq) (add 874 (c340 s h eq) (add 898 (c341 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1440 : Cut (present s) (2^490 ||| 2^1641) 92244128982622585015359972611655687875717931479966428967731244194196637602837388363178157840509548352767390533788526347486950105127707978901305980336496766505161193135151019134005320040874855549492303941156179264651113325482490112131178273740659025102470477797414887768163938797738334600407423100112298695458816 := propagate (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 892 (c305 s h eq) (add 826 (c264 s h eq) (add 790 (c338 s h eq) (add 874 (c340 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1441 : Cut (present s) (2^447 ||| 2^490 ||| 2^845) 0 := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1653 (c885 s h eq) (add 593 (c1417 s h eq) (add 856 (c432 s h eq) (add 892 (c305 s h eq) (add 826 (c264 s h eq) (add 1747 (c259 s h eq) (add 1642 (c258 s h eq) (add 1606 (c257 s h eq) (add 1582 (c256 s h eq) (add 1570 (c255 s h eq) (add 1569 (c254 s h eq) (add 850 (c374 s h eq) (add 895 (c388 s h eq) (add 1581 (c521 s h eq) (add 843 (c1439 s h eq) (add 802 (c393 s h eq) (add 1654 (c878 s h eq) (add 1021 (c401 s h eq) (add 832 (c395 s h eq) (add 844 (c396 s h eq) (add 898 (c399 s h eq) (add 940 (c400 s h eq) (add 1024 (c402 s h eq) (add 1033 (c403 s h eq) (add 808 (c394 s h eq) (add 1599 (c567 s h eq) (add 1600 (c1019 s h eq) (add 1558 (c7 s h) (add 916 (c547 s h eq) (add 1605 (c1408 s h eq) (add 1641 (c1440 s h eq) (add 1557 (c6 s h) (add 790 (c405 s h eq) (add 874 (c308 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1442 : Cut (present s) (2^490 ||| 2^845) 0 := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 1653 (c885 s h eq) (add 491 (c252 s h eq) (add 725 (c253 s h eq) (add 855 (c365 s h eq) (add 591 (c1383 s h eq) (add 636 (c1396 s h eq) (add 639 (c1414 s h eq) (add 593 (c1417 s h eq) (add 531 (c1420 s h eq) (add 687 (c1421 s h eq) (add 459 (c1422 s h eq) (add 627 (c1426 s h eq) (add 447 (c1441 s h eq) (add 495 (c1419 s h eq) (add 509 (c280 s h eq) (add 677 (c508 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1443 : Cut (present s) (2^495) (2^724 ||| 2^688 ||| 2^593 ||| 2^508 ||| 2^490) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 592 (c1079 s h eq) (add 628 (c1103 s h eq) (add 676 (c1 s h) (add 677 (c1115 s h eq) (add 725 (c1116 s h eq) (add 491 (c1128 s h eq) (add 509 (c1171 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1444 : Cut (present s) (2^725) (2^724 ||| 2^688 ||| 2^508 ||| 2^490) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 592 (c1065 s h eq) (add 628 (c1092 s h eq) (add 676 (c1116 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1445 : Cut (present s) (2^491 ||| 2^1557 ||| 2^1558) (2^1664 ||| 2^1655 ||| 2^1649 ||| 2^1613 ||| 2^1577) := propagate (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1571 (c316 s h eq) (add 0 (c1437 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1446 : Cut (present s) (2^491 ||| 2^1557 ||| 2^1747) (2^1664 ||| 2^1655 ||| 2^1649 ||| 2^1613 ||| 2^1577 ||| 2^1571) := propagate (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1583 (c800 s h eq) (add 1559 (c827 s h eq) (add 1601 (c890 s h eq) (add 1667 (c895 s h eq) (add 1748 (c896 s h eq) (add 1790 (c897 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1447 : Cut (present s) (2^491 ||| 2^844 ||| 2^845) (2^1032) := propagate (add 1653 (c885 s h eq) (add 1569 (c797 s h eq) (add 939 (c1425 s h eq) (add 855 (c852 s h eq) (add 843 (c396 s h eq) (add 0 (c1412 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1448 : Cut (present s) (2^491 ||| 2^845 ||| 2^892) (2^1032 ||| 2^831 ||| 2^801) := propagate (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 1653 (c885 s h eq) (add 1569 (c797 s h eq) (add 939 (c1425 s h eq) (add 855 (c852 s h eq) (add 849 (c364 s h eq) (add 891 (c434 s h eq) (add 843 (c1164 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1449 : Cut (present s) (2^491 ||| 2^639 ||| 2^845 ||| 2^1557) (2^1654 ||| 2^1642 ||| 2^1613 ||| 2^1606 ||| 2^1577 ||| 2^1571 ||| 2^1024 ||| 2^874 ||| 2^856 ||| 2^826 ||| 2^808 ||| 2^790) := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1032 (c678 s h eq) (add 844 (c1447 s h eq) (add 1649 (c385 s h eq) (add 1664 (c420 s h eq) (add 1655 (c684 s h eq) (add 1558 (c1445 s h eq) (add 895 (c390 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1583 (c800 s h eq) (add 1582 (c799 s h eq) (add 1570 (c798 s h eq) (add 850 (c374 s h eq) (add 1747 (c1446 s h eq) (add 1600 (c7 s h) (add 832 (c669 s h eq) (add 1601 (c673 s h eq) (add 831 (c687 s h eq) (add 1748 (c691 s h eq) (add 1790 (c694 s h eq) (add 1021 (c709 s h eq) (add 1559 (c670 s h eq) (add 1667 (c8 s h) (add 940 (c680 s h eq) (add 1033 (c688 s h eq) (add 898 (c708 s h eq) (add 801 (c1149 s h eq) (add 802 (c1151 s h eq) (add 892 (c1448 s h eq) (add 916 (c698 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1450 : Cut (present s) (2^491 ||| 2^639 ||| 2^845) 293321663862031437570841226946079170584454287858924167810039189699686652209142623934875174368955932711721508362715586699306478084920776297980467075529229854861841288391183266339267911432568398561367815509485512447486778359672880516806636811648273915353248175207527586523392158727714216367791412841540827853717847364975577230815292816821004282896875834142849516902574947841941399285832071098231609331630830623503412542631042493642678607515280088415902313429620924983374564622164680060931760193536 := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1664 (c420 s h eq) (add 895 (c390 s h eq) (add 1582 (c799 s h eq) (add 1570 (c798 s h eq) (add 1569 (c797 s h eq) (add 1653 (c885 s h eq) (add 1649 (c385 s h eq) (add 850 (c374 s h eq) (add 1654 (c1436 s h eq) (add 1557 (c6 s h) (add 1032 (c678 s h eq) (add 1655 (c684 s h eq) (add 1558 (c1445 s h eq) (add 844 (c1447 s h eq) (add 1571 (c1449 s h eq) (add 801 (c533 s h eq) (add 802 (c703 s h eq) (add 1747 (c887 s h eq) (add 940 (c1165 s h eq) (add 1021 (c1166 s h eq) (add 1600 (c7 s h) (add 832 (c669 s h eq) (add 831 (c687 s h eq) (add 1033 (c688 s h eq) (add 916 (c698 s h eq) (add 898 (c708 s h eq) (add 892 (c4 s h) (add 0 (c1448 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1451 : Cut (present s) (2^491 ||| 2^676 ||| 2^1605) 0 := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1642 (c1125 s h eq) (add 1606 (c1124 s h eq) (add 1582 (c799 s h eq) (add 1570 (c798 s h eq) (add 1600 (c665 s h eq) (add 1654 (c740 s h eq) (add 1558 (c1137 s h eq) (add 1747 (c1156 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1452 : Cut (present s) (2^491 ||| 2^801 ||| 2^1558) (2^1790 ||| 2^1748 ||| 2^1664 ||| 2^1655 ||| 2^1649 ||| 2^1613 ||| 2^1601 ||| 2^1577 ||| 2^1559) := propagate (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1583 (c800 s h eq) (add 1571 (c533 s h eq) (add 1667 (c1140 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1453 : Cut (present s) (2^802 ||| 2^845 ||| 2^1599) (2^855) := propagate (add 1032 (c928 s h eq) (add 831 (c367 s h eq) (add 843 (c393 s h eq) (add 0 (c1401 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1454 : Cut (present s) (2^491 ||| 2^676 ||| 2^845) (2^495 ||| 2^447) := propagate (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 855 (c852 s h eq) (add 459 (c1422 s h eq) (add 1653 (c885 s h eq) (add 1569 (c797 s h eq) (add 939 (c1425 s h eq) (add 696 (c860 s h eq) (add 678 (c859 s h eq) (add 513 (c806 s h eq) (add 489 (c804 s h eq) (add 417 (c803 s h eq) (add 405 (c802 s h eq) (add 1582 (c799 s h eq) (add 1570 (c798 s h eq) (add 1649 (c385 s h eq) (add 850 (c374 s h eq) (add 849 (c364 s h eq) (add 790 (c1117 s h eq) (add 808 (c1118 s h eq) (add 826 (c1119 s h eq) (add 1581 (c1122 s h eq) (add 1606 (c1124 s h eq) (add 1577 (c1126 s h eq) (add 1613 (c1127 s h eq) (add 591 (c1131 s h eq) (add 627 (c1132 s h eq) (add 636 (c1133 s h eq) (add 675 (c1134 s h eq) (add 687 (c1135 s h eq) (add 723 (c1136 s h eq) (add 1024 (c1147 s h eq) (add 1641 (c1123 s h eq) (add 531 (c1130 s h eq) (add 856 (c1155 s h eq) (add 1642 (c1125 s h eq) (add 507 (c1129 s h eq) (add 874 (c1153 s h eq) (add 639 (c0 s h) (add 895 (c390 s h eq) (add 1664 (c420 s h eq) (add 1605 (c1451 s h eq) (add 1654 (c1436 s h eq) (add 1599 (c1450 s h eq) (add 1033 (c325 s h eq) (add 831 (c367 s h eq) (add 1601 (c409 s h eq) (add 1748 (c413 s h eq) (add 1790 (c414 s h eq) (add 898 (c647 s h eq) (add 1021 (c648 s h eq) (add 1600 (c664 s h eq) (add 1747 (c821 s h eq) (add 1032 (c928 s h eq) (add 832 (c640 s h eq) (add 1558 (c7 s h) (add 844 (c1447 s h eq) (add 916 (c547 s h eq) (add 1655 (c445 s h eq) (add 1559 (c326 s h eq) (add 801 (c1452 s h eq) (add 892 (c1448 s h eq) (add 802 (c1453 s h eq) (add 940 (c4 s h) (add 843 (c400 s h eq) (add 891 (c438 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1455 : Cut (present s) (2^491 ||| 2^628 ||| 2^845) (2^495 ||| 2^447) := propagate (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 855 (c852 s h eq) (add 459 (c1422 s h eq) (add 1653 (c885 s h eq) (add 1569 (c797 s h eq) (add 939 (c1425 s h eq) (add 696 (c860 s h eq) (add 678 (c859 s h eq) (add 513 (c806 s h eq) (add 489 (c804 s h eq) (add 417 (c803 s h eq) (add 405 (c802 s h eq) (add 849 (c364 s h eq) (add 831 (c1093 s h eq) (add 891 (c1096 s h eq) (add 1032 (c1098 s h eq) (add 531 (c1104 s h eq) (add 591 (c1105 s h eq) (add 627 (c1106 s h eq) (add 636 (c1107 s h eq) (add 639 (c1108 s h eq) (add 675 (c1109 s h eq) (add 687 (c1110 s h eq) (add 723 (c1111 s h eq) (add 843 (c1112 s h eq) (add 507 (c0 s h) (add 801 (c3 s h) (add 0 (c484 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1456 : Cut (present s) (2^491 ||| 2^845) (2^724 ||| 2^688 ||| 2^508 ||| 2^495 ||| 2^447) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 490 (c1442 s h eq) (add 1653 (c885 s h eq) (add 1569 (c797 s h eq) (add 1570 (c798 s h eq) (add 1582 (c799 s h eq) (add 676 (c1454 s h eq) (add 628 (c1455 s h eq) (add 592 (c1 s h) (add 1599 (c1069 s h eq) (add 1605 (c1070 s h eq) (add 1641 (c1071 s h eq) (add 1600 (c1073 s h eq) (add 1606 (c1074 s h eq) (add 1642 (c1075 s h eq) (add 1654 (c1076 s h eq) (add 1747 (c1077 s h eq) (add 1558 (c7 s h) (add 1581 (c263 s h eq) (add 1557 (c1078 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1457 : Cut (present s) (2^509 ||| 2^592) (2^1653 ||| 2^495 ||| 2^447) := propagate (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1606 (c1088 s h eq) (add 696 (c336 s h eq) (add 678 (c334 s h eq) (add 513 (c282 s h eq) (add 507 (c281 s h eq) (add 459 (c279 s h eq) (add 417 (c278 s h eq) (add 405 (c1066 s h eq) (add 1599 (c1069 s h eq) (add 1605 (c1070 s h eq) (add 1641 (c1071 s h eq) (add 1600 (c1073 s h eq) (add 1642 (c1075 s h eq) (add 1654 (c1076 s h eq) (add 1747 (c1077 s h eq) (add 531 (c1080 s h eq) (add 591 (c1081 s h eq) (add 627 (c1082 s h eq) (add 636 (c1083 s h eq) (add 639 (c1084 s h eq) (add 675 (c1085 s h eq) (add 687 (c1086 s h eq) (add 723 (c1087 s h eq) (add 489 (c0 s h) (add 1569 (c975 s h eq) (add 1581 (c976 s h eq) (add 1570 (c977 s h eq) (add 1557 (c6 s h) (add 1582 (c826 s h eq) (add 1558 (c1078 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1458 : Cut (present s) (2^628 ||| 2^845) (2^891 ||| 2^801) := propagate (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 849 (c364 s h eq) (add 831 (c1093 s h eq) (add 855 (c1095 s h eq) (add 939 (c1097 s h eq) (add 1032 (c1098 s h eq) (add 843 (c1112 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1459 : Cut (present s) (2^939) (2^1653 ||| 2^1605) := propagate (add 1557 (c677 s h eq) (add 1569 (c955 s h eq) (add 1599 (c956 s h eq) (add 0 (c1402 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1460 : Cut (present s) (2^509 ||| 2^874 ||| 2^1641) (2^723 ||| 2^687 ||| 2^675 ||| 2^636 ||| 2^627 ||| 2^591 ||| 2^531 ||| 2^495 ||| 2^489 ||| 2^447) := propagate (add 678 (c334 s h eq) (add 513 (c282 s h eq) (add 459 (c279 s h eq) (add 417 (c278 s h eq) (add 405 (c725 s h eq) (add 639 (c1250 s h eq) (add 0 (c1418 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1461 : Cut (present s) (2^405 ||| 2^509 ||| 2^845 ||| 2^1557) 69773777906971026462121801470553592889085685875974208903333688877848345649645003990099880658118854484953340347582461295680659384524197976623268602293856079471495305467770603121230719739110702543698582903055590833949098184073909086265234238169024251048838699693842493206487754560164067306291187889990814509774228107156773612791839998578615561619482202415293165499120483491983773783842618780038601261759702883249246475712857500835175044373688702095086144303097410677251846030053038804316813355021786152073394304357033401196991681220625630208 := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 37 (c10 s h eq) (add 43 (c11 s h eq) (add 55 (c12 s h eq) (add 67 (c13 s h eq) (add 79 (c14 s h eq) (add 85 (c15 s h eq) (add 109 (c16 s h eq) (add 133 (c17 s h eq) (add 136 (c18 s h eq) (add 139 (c19 s h eq) (add 142 (c20 s h eq) (add 145 (c21 s h eq) (add 151 (c22 s h eq) (add 154 (c23 s h eq) (add 157 (c24 s h eq) (add 160 (c25 s h eq) (add 163 (c26 s h eq) (add 166 (c27 s h eq) (add 169 (c28 s h eq) (add 175 (c29 s h eq) (add 178 (c30 s h eq) (add 181 (c31 s h eq) (add 184 (c32 s h eq) (add 196 (c33 s h eq) (add 202 (c34 s h eq) (add 208 (c35 s h eq) (add 214 (c36 s h eq) (add 220 (c37 s h eq) (add 223 (c38 s h eq) (add 226 (c39 s h eq) (add 229 (c40 s h eq) (add 232 (c41 s h eq) (add 235 (c42 s h eq) (add 238 (c43 s h eq) (add 244 (c44 s h eq) (add 247 (c45 s h eq) (add 250 (c46 s h eq) (add 259 (c47 s h eq) (add 262 (c48 s h eq) (add 268 (c49 s h eq) (add 271 (c50 s h eq) (add 274 (c51 s h eq) (add 277 (c52 s h eq) (add 280 (c53 s h eq) (add 292 (c54 s h eq) (add 298 (c55 s h eq) (add 310 (c56 s h eq) (add 358 (c70 s h eq) (add 316 (c57 s h eq) (add 319 (c58 s h eq) (add 322 (c59 s h eq) (add 325 (c60 s h eq) (add 328 (c61 s h eq) (add 331 (c62 s h eq) (add 334 (c63 s h eq) (add 337 (c64 s h eq) (add 355 (c69 s h eq) (add 343 (c65 s h eq) (add 346 (c66 s h eq) (add 349 (c67 s h eq) (add 352 (c68 s h eq) (add 1606 (c1088 s h eq) (add 1583 (c277 s h eq) (add 1577 (c276 s h eq) (add 1642 (c993 s h eq) (add 19 (c1191 s h eq) (add 70 (c1202 s h eq) (add 118 (c1212 s h eq) (add 211 (c1221 s h eq) (add 1600 (c7 s h) (add 1601 (c673 s h eq) (add 1748 (c691 s h eq) (add 22 (c1192 s h eq) (add 34 (c1195 s h eq) (add 61 (c1200 s h eq) (add 148 (c1217 s h eq) (add 205 (c1220 s h eq) (add 1664 (c1397 s h eq) (add 31 (c1194 s h eq) (add 40 (c1196 s h eq) (add 46 (c1197 s h eq) (add 58 (c1199 s h eq) (add 127 (c1215 s h eq) (add 130 (c1216 s h eq) (add 172 (c1218 s h eq) (add 199 (c1219 s h eq) (add 217 (c1222 s h eq) (add 253 (c1224 s h eq) (add 289 (c1227 s h eq) (add 304 (c1230 s h eq) (add 340 (c1233 s h eq) (add 0 (c9 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1462 : Cut (present s) (2^509 ||| 2^676 ||| 2^843 ||| 2^845 ||| 2^1557) (2^1582 ||| 2^1032 ||| 2^831 ||| 2^531 ||| 2^495 ||| 2^447) := propagate (add 1018 (c171 s h eq) (add 1015 (c170 s h eq) (add 1012 (c168 s h eq) (add 880 (c142 s h eq) (add 1000 (c166 s h eq) (add 997 (c165 s h eq) (add 994 (c164 s h eq) (add 991 (c163 s h eq) (add 988 (c161 s h eq) (add 853 (c140 s h eq) (add 1108 (c183 s h eq) (add 1492 (c187 s h eq) (add 1105 (c182 s h eq) (add 976 (c159 s h eq) (add 847 (c137 s h eq) (add 970 (c158 s h eq) (add 838 (c135 s h eq) (add 835 (c134 s h eq) (add 1084 (c181 s h eq) (add 1468 (c186 s h eq) (add 1081 (c180 s h eq) (add 952 (c157 s h eq) (add 949 (c156 s h eq) (add 946 (c155 s h eq) (add 943 (c154 s h eq) (add 814 (c131 s h eq) (add 811 (c130 s h eq) (add 937 (c152 s h eq) (add 1060 (c179 s h eq) (add 928 (c150 s h eq) (add 925 (c149 s h eq) (add 922 (c148 s h eq) (add 1048 (c178 s h eq) (add 919 (c147 s h eq) (add 1045 (c177 s h eq) (add 1042 (c176 s h eq) (add 1039 (c175 s h eq) (add 1036 (c173 s h eq) (add 904 (c144 s h eq) (add 901 (c143 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 892 (c1174 s h eq) (add 832 (c395 s h eq) (add 1033 (c403 s h eq) (add 1021 (c401 s h eq) (add 850 (c374 s h eq) (add 898 (c399 s h eq) (add 826 (c1119 s h eq) (add 916 (c310 s h eq) (add 895 (c398 s h eq) (add 790 (c1117 s h eq) (add 808 (c1118 s h eq) (add 856 (c1188 s h eq) (add 1024 (c1147 s h eq) (add 844 (c396 s h eq) (add 802 (c393 s h eq) (add 940 (c400 s h eq) (add 874 (c4 s h) (add 88 (c1206 s h eq) (add 307 (c1231 s h eq) (add 256 (c1225 s h eq) (add 241 (c1223 s h eq) (add 106 (c1209 s h eq) (add 100 (c1207 s h eq) (add 76 (c1204 s h eq) (add 64 (c1201 s h eq) (add 52 (c1198 s h eq) (add 28 (c1193 s h eq) (add 16 (c1190 s h eq) (add 10 (c1189 s h eq) (add 1747 (c1159 s h eq) (add 1790 (c692 s h eq) (add 1570 (c1246 s h eq) (add 265 (c1226 s h eq) (add 82 (c1205 s h eq) (add 73 (c1203 s h eq) (add 1655 (c689 s h eq) (add 1654 (c878 s h eq) (add 1653 (c885 s h eq) (add 1605 (c1173 s h eq) (add 939 (c1459 s h eq) (add 1607 (c1175 s h eq) (add 855 (c1187 s h eq) (add 489 (c1170 s h eq) (add 313 (c1232 s h eq) (add 301 (c1229 s h eq) (add 295 (c1228 s h eq) (add 124 (c1214 s h eq) (add 121 (c1213 s h eq) (add 115 (c1211 s h eq) (add 112 (c1210 s h eq) (add 103 (c1208 s h eq) (add 1595 (c1169 s h eq) (add 723 (c1136 s h eq) (add 687 (c1135 s h eq) (add 675 (c1134 s h eq) (add 636 (c1133 s h eq) (add 627 (c1132 s h eq) (add 591 (c1131 s h eq) (add 1613 (c1127 s h eq) (add 1606 (c1088 s h eq) (add 678 (c334 s h eq) (add 513 (c282 s h eq) (add 459 (c279 s h eq) (add 417 (c278 s h eq) (add 1583 (c277 s h eq) (add 1577 (c276 s h eq) (add 1558 (c1247 s h eq) (add 1559 (c1253 s h eq) (add 405 (c1461 s h eq) (add 639 (c1418 s h eq) (add 1664 (c420 s h eq) (add 1642 (c1252 s h eq) (add 1600 (c7 s h) (add 1601 (c673 s h eq) (add 1748 (c691 s h eq) (add 0 (c1397 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1463 : Cut (present s) (2^509 ||| 2^676 ||| 2^845) (2^1582 ||| 2^1032 ||| 2^891 ||| 2^831 ||| 2^531 ||| 2^495 ||| 2^447) := propagate (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1653 (c885 s h eq) (add 1605 (c1173 s h eq) (add 939 (c1459 s h eq) (add 892 (c1174 s h eq) (add 856 (c1188 s h eq) (add 855 (c1187 s h eq) (add 489 (c1170 s h eq) (add 1024 (c1147 s h eq) (add 723 (c1136 s h eq) (add 687 (c1135 s h eq) (add 675 (c1134 s h eq) (add 636 (c1133 s h eq) (add 627 (c1132 s h eq) (add 591 (c1131 s h eq) (add 1581 (c1122 s h eq) (add 826 (c1119 s h eq) (add 808 (c1118 s h eq) (add 790 (c1117 s h eq) (add 1606 (c1088 s h eq) (add 678 (c334 s h eq) (add 916 (c310 s h eq) (add 513 (c282 s h eq) (add 459 (c279 s h eq) (add 417 (c278 s h eq) (add 801 (c267 s h eq) (add 850 (c374 s h eq) (add 849 (c364 s h eq) (add 843 (c3 s h) (add 802 (c393 s h eq) (add 895 (c398 s h eq) (add 1654 (c878 s h eq) (add 1021 (c401 s h eq) (add 832 (c395 s h eq) (add 844 (c396 s h eq) (add 898 (c399 s h eq) (add 940 (c400 s h eq) (add 1033 (c403 s h eq) (add 1569 (c1245 s h eq) (add 1570 (c1246 s h eq) (add 874 (c4 s h) (add 1747 (c1159 s h eq) (add 1641 (c1460 s h eq) (add 1557 (c1462 s h eq) (add 1599 (c6 s h) (add 405 (c327 s h eq) (add 1600 (c664 s h eq) (add 639 (c1418 s h eq) (add 1664 (c420 s h eq) (add 1642 (c1252 s h eq) (add 1558 (c1385 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1464 : Cut (present s) (2^509 ||| 2^676 ||| 2^831 ||| 2^845 ||| 2^1641) (2^1654 ||| 2^1582 ||| 2^531 ||| 2^495 ||| 2^447) := propagate (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 940 (c378 s h eq) (add 844 (c373 s h eq) (add 1748 (c386 s h eq) (add 1033 (c381 s h eq) (add 1021 (c379 s h eq) (add 832 (c372 s h eq) (add 1661 (c1176 s h eq) (add 1607 (c1175 s h eq) (add 892 (c1174 s h eq) (add 856 (c1188 s h eq) (add 489 (c1170 s h eq) (add 1595 (c1169 s h eq) (add 1024 (c1147 s h eq) (add 723 (c1136 s h eq) (add 687 (c1135 s h eq) (add 675 (c1134 s h eq) (add 636 (c1133 s h eq) (add 627 (c1132 s h eq) (add 591 (c1131 s h eq) (add 1613 (c1127 s h eq) (add 826 (c1119 s h eq) (add 808 (c1118 s h eq) (add 790 (c1117 s h eq) (add 1606 (c1088 s h eq) (add 678 (c334 s h eq) (add 916 (c310 s h eq) (add 1643 (c297 s h eq) (add 513 (c282 s h eq) (add 459 (c279 s h eq) (add 417 (c278 s h eq) (add 1583 (c277 s h eq) (add 1577 (c276 s h eq) (add 1649 (c385 s h eq) (add 850 (c374 s h eq) (add 802 (c339 s h eq) (add 405 (c725 s h eq) (add 1642 (c1003 s h eq) (add 1655 (c1008 s h eq) (add 1664 (c1010 s h eq) (add 1667 (c1011 s h eq) (add 1570 (c1242 s h eq) (add 874 (c1460 s h eq) (add 639 (c1418 s h eq) (add 895 (c390 s h eq) (add 1790 (c644 s h eq) (add 1601 (c641 s h eq) (add 1600 (c687 s h eq) (add 898 (c4 s h) (add 1571 (c1251 s h eq) (add 1559 (c8 s h) (add 1558 (c363 s h eq) (add 1747 (c1027 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1465 : Cut (present s) (2^1570) 92244128982622585015359972611655687875715851320376037517284223781349851665752111578429235379850515531875421349459636875833889039767031493057149647132347158254681554864584027935342875943523088942017658024021587156608208939354375399992019125066175005775117287720377724212658016918445372672651529130230834303860736 := propagate (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 802 (c813 s h eq) (add 898 (c829 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1466 : Cut (present s) (2^1557 ||| 2^1558) (2^1664 ||| 2^1661 ||| 2^1655 ||| 2^1649 ||| 2^1643 ||| 2^1613 ||| 2^1607 ||| 2^1595 ||| 2^1577) := propagate (add 1571 (c1437 s h eq) (add 0 (c316 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1467 : Cut (present s) (2^1557 ||| 2^1642) 69773777906978958822287934461590917559180414193058958112716548371962440430360998144075427679390670899524742894327037559367593431047238488560895838392898357385446230066249595427453563728086093228767697111979090733113962035356664286252005255350268213789314802379166934272975012891846409604316984017576183429506061399968663505903666702888888480830042166563519859940877596311503217911745430343027712320650501474969858079701739321660113504539273303742623531667533481400643331558822640084873958495593849987904776766949536076485852031734496886784 := propagate (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1559 (c1186 s h eq) (add 1571 (c1185 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1468 : Cut (present s) (2^639 ||| 2^831 ||| 2^845 ||| 2^1557) 7932360166132991037324662714623855482926277443097515897485179456897855834935139586755778176068263985888490107864833273680531312219117076065202788484733108704684569141459558268770327692854014092373134336714010936723785928339249841014242742273272392728859185874065178275231080820762648373385162366171342161723531424448856891676135580686650248348563552468561167785524417205720346644580490141997352561088029614502773180190395582931371372295348585924826937249090796822655139929600407135545210170745850489565386657343292027579662336 := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1655 (c684 s h eq) (add 940 (c378 s h eq) (add 844 (c373 s h eq) (add 1748 (c386 s h eq) (add 1033 (c381 s h eq) (add 1021 (c379 s h eq) (add 832 (c372 s h eq) (add 1649 (c385 s h eq) (add 850 (c374 s h eq) (add 895 (c390 s h eq) (add 1664 (c420 s h eq) (add 1667 (c643 s h eq) (add 1790 (c644 s h eq) (add 1601 (c641 s h eq) (add 1600 (c687 s h eq) (add 1558 (c1466 s h eq) (add 1642 (c1467 s h eq) (add 1570 (c7 s h) (add 874 (c1248 s h eq) (add 0 (c1465 s h eq) (nil (present s))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1469 : Cut (present s) (2^509 ||| 2^676 ||| 2^831 ||| 2^845) (2^1582 ||| 2^1569 ||| 2^531 ||| 2^495 ||| 2^447) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 1749 (c224 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1599 (c367 s h eq) (add 1661 (c1176 s h eq) (add 1607 (c1175 s h eq) (add 892 (c1174 s h eq) (add 856 (c1188 s h eq) (add 489 (c1170 s h eq) (add 1605 (c1173 s h eq) (add 1595 (c1169 s h eq) (add 1024 (c1147 s h eq) (add 723 (c1136 s h eq) (add 687 (c1135 s h eq) (add 675 (c1134 s h eq) (add 636 (c1133 s h eq) (add 627 (c1132 s h eq) (add 591 (c1131 s h eq) (add 1613 (c1127 s h eq) (add 1581 (c1122 s h eq) (add 826 (c1119 s h eq) (add 808 (c1118 s h eq) (add 790 (c1117 s h eq) (add 1606 (c1088 s h eq) (add 696 (c336 s h eq) (add 678 (c334 s h eq) (add 916 (c310 s h eq) (add 1643 (c297 s h eq) (add 513 (c282 s h eq) (add 507 (c281 s h eq) (add 459 (c279 s h eq) (add 417 (c278 s h eq) (add 1583 (c277 s h eq) (add 1577 (c276 s h eq) (add 1653 (c885 s h eq) (add 1654 (c1436 s h eq) (add 1641 (c1464 s h eq) (add 1557 (c6 s h) (add 1747 (c1234 s h eq) (add 639 (c1468 s h eq) (add 405 (c0 s h) (add 1558 (c991 s h eq) (add 1570 (c992 s h eq) (add 1642 (c993 s h eq) (add 1600 (c995 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1470 : Cut (present s) (2^509 ||| 2^676 ||| 2^831 ||| 2^845) (2^1582 ||| 2^531 ||| 2^495 ||| 2^447) := propagate (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 892 (c1174 s h eq) (add 856 (c1188 s h eq) (add 1024 (c1147 s h eq) (add 826 (c1119 s h eq) (add 808 (c1118 s h eq) (add 790 (c1117 s h eq) (add 916 (c310 s h eq) (add 850 (c374 s h eq) (add 832 (c372 s h eq) (add 1021 (c379 s h eq) (add 1033 (c381 s h eq) (add 844 (c373 s h eq) (add 940 (c378 s h eq) (add 1569 (c1469 s h eq) (add 874 (c423 s h eq) (add 802 (c812 s h eq) (add 895 (c822 s h eq) (add 898 (c1239 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1471 : Cut (present s) (2^509 ||| 2^845) (2^724 ||| 2^688 ||| 2^508 ||| 2^495 ||| 2^447) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 490 (c1442 s h eq) (add 1653 (c885 s h eq) (add 801 (c267 s h eq) (add 592 (c1457 s h eq) (add 891 (c1327 s h eq) (add 628 (c1458 s h eq) (add 531 (c1347 s h eq) (add 676 (c1 s h) (add 1582 (c1348 s h eq) (add 1581 (c1122 s h eq) (add 1605 (c1173 s h eq) (add 831 (c1470 s h eq) (add 1032 (c1463 s h eq) (add 1557 (c678 s h eq) (add 1641 (c728 s h eq) (add 1569 (c927 s h eq) (add 1599 (c928 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1472 : Cut (present s) (2^677) (2^724 ||| 2^688 ||| 2^508 ||| 2^490) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 592 (c1064 s h eq) (add 628 (c1091 s h eq) (add 676 (c1115 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1473 : Cut (present s) (2^628 ||| 2^845) (2^725 ||| 2^677 ||| 2^509 ||| 2^447) := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 593 (c1089 s h eq) (add 495 (c1103 s h eq) (add 491 (c1455 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1474 : Cut (present s) (2^592 ||| 2^845) (2^724 ||| 2^688 ||| 2^509 ||| 2^508 ||| 2^447) := propagate (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 490 (c1442 s h eq) (add 677 (c1472 s h eq) (add 725 (c1444 s h eq) (add 593 (c1062 s h eq) (add 495 (c1079 s h eq) (add 491 (c2 s h) (add 0 (c1456 s h eq) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1475 : Cut (present s) (2^845) (2^724 ||| 2^688 ||| 2^509 ||| 2^508 ||| 2^447) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 533 (c81 s h eq) (add 680 (c105 s h eq) (add 2219 (c246 s h eq) (add 683 (c108 s h eq) (add 686 (c111 s h eq) (add 2225 (c247 s h eq) (add 689 (c1338 s h eq) (add 698 (c113 s h eq) (add 701 (c116 s h eq) (add 587 (c90 s h eq) (add 722 (c123 s h eq) (add 605 (c95 s h eq) (add 629 (c1382 s h eq) (add 497 (c74 s h eq) (add 490 (c1442 s h eq) (add 677 (c1472 s h eq) (add 725 (c1444 s h eq) (add 628 (c1473 s h eq) (add 592 (c1474 s h eq) (add 676 (c1 s h) (add 593 (c1113 s h eq) (add 495 (c1443 s h eq) (add 491 (c2 s h) (add 0 (c1456 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1476 : Cut (present s) (2^495) (2^724 ||| 2^688 ||| 2^508 ||| 2^490) := propagate (add 593 (c964 s h eq) (add 0 (c1443 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1477 : Cut (present s) (2^1032) (2^1653 ||| 2^1641 ||| 2^1605 ||| 2^1581 ||| 2^1569) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1557 (c678 s h eq) (add 1599 (c928 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1478 : Cut (present s) (2^509 ||| 2^831 ||| 2^845 ||| 2^1557) (2^1654 ||| 2^724) := propagate (add 496 (c73 s h eq) (add 604 (c94 s h eq) (add 1492 (c187 s h eq) (add 721 (c122 s h eq) (add 586 (c89 s h eq) (add 700 (c115 s h eq) (add 1468 (c186 s h eq) (add 697 (c112 s h eq) (add 685 (c110 s h eq) (add 682 (c107 s h eq) (add 679 (c104 s h eq) (add 532 (c80 s h eq) (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 688 (c1255 s h eq) (add 508 (c782 s h eq) (add 490 (c1442 s h eq) (add 495 (c1476 s h eq) (add 447 (c1471 s h eq) (add 1667 (c1236 s h eq) (add 1790 (c1016 s h eq) (add 1601 (c1015 s h eq) (add 1600 (c685 s h eq) (add 1747 (c1243 s h eq) (add 1748 (c386 s h eq) (add 628 (c1101 s h eq) (add 592 (c1067 s h eq) (add 676 (c1 s h) (add 1661 (c1176 s h eq) (add 1607 (c1175 s h eq) (add 1595 (c1169 s h eq) (add 1613 (c1127 s h eq) (add 1582 (c998 s h eq) (add 1664 (c418 s h eq) (add 1649 (c385 s h eq) (add 1606 (c1088 s h eq) (add 1643 (c297 s h eq) (add 1583 (c277 s h eq) (add 1577 (c276 s h eq) (add 1655 (c684 s h eq) (add 1559 (c1235 s h eq) (add 1558 (c1466 s h eq) (add 1642 (c1467 s h eq) (add 1571 (c8 s h) (add 1570 (c7 s h) (add 0 (c1184 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1479 : Cut (present s) (2^509 ||| 2^831 ||| 2^845) (2^1569 ||| 2^724) := propagate (add 496 (c73 s h eq) (add 604 (c94 s h eq) (add 721 (c122 s h eq) (add 586 (c89 s h eq) (add 700 (c115 s h eq) (add 697 (c112 s h eq) (add 685 (c110 s h eq) (add 682 (c107 s h eq) (add 679 (c104 s h eq) (add 532 (c80 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 688 (c1255 s h eq) (add 508 (c782 s h eq) (add 490 (c1442 s h eq) (add 495 (c1476 s h eq) (add 447 (c1471 s h eq) (add 1667 (c1236 s h eq) (add 1790 (c1016 s h eq) (add 1601 (c1015 s h eq) (add 1600 (c685 s h eq) (add 940 (c378 s h eq) (add 844 (c373 s h eq) (add 1747 (c1243 s h eq) (add 1748 (c386 s h eq) (add 1033 (c381 s h eq) (add 1021 (c379 s h eq) (add 832 (c372 s h eq) (add 1599 (c367 s h eq) (add 628 (c1101 s h eq) (add 592 (c1067 s h eq) (add 676 (c1 s h) (add 1661 (c1176 s h eq) (add 1607 (c1175 s h eq) (add 892 (c1174 s h eq) (add 856 (c1188 s h eq) (add 1605 (c1173 s h eq) (add 1595 (c1169 s h eq) (add 1024 (c1147 s h eq) (add 1613 (c1127 s h eq) (add 826 (c1119 s h eq) (add 808 (c1118 s h eq) (add 790 (c1117 s h eq) (add 1582 (c998 s h eq) (add 1581 (c521 s h eq) (add 1664 (c418 s h eq) (add 895 (c388 s h eq) (add 1653 (c885 s h eq) (add 1649 (c385 s h eq) (add 1606 (c1088 s h eq) (add 916 (c310 s h eq) (add 1643 (c297 s h eq) (add 850 (c291 s h eq) (add 1583 (c277 s h eq) (add 1577 (c276 s h eq) (add 1654 (c1436 s h eq) (add 1557 (c1478 s h eq) (add 1641 (c6 s h) (add 802 (c339 s h eq) (add 1642 (c1003 s h eq) (add 1655 (c1008 s h eq) (add 874 (c1244 s h eq) (add 1570 (c1242 s h eq) (add 898 (c4 s h) (add 1558 (c7 s h) (add 1571 (c1251 s h eq) (add 1559 (c363 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1480 : Cut (present s) (2^509 ||| 2^831 ||| 2^845) (2^724) := propagate (add 496 (c73 s h eq) (add 604 (c94 s h eq) (add 721 (c122 s h eq) (add 586 (c89 s h eq) (add 700 (c115 s h eq) (add 697 (c112 s h eq) (add 685 (c110 s h eq) (add 682 (c107 s h eq) (add 679 (c104 s h eq) (add 532 (c80 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 688 (c1255 s h eq) (add 508 (c782 s h eq) (add 490 (c1442 s h eq) (add 495 (c1476 s h eq) (add 447 (c1471 s h eq) (add 628 (c1101 s h eq) (add 592 (c1067 s h eq) (add 676 (c1 s h) (add 892 (c1174 s h eq) (add 856 (c1188 s h eq) (add 1024 (c1147 s h eq) (add 826 (c1119 s h eq) (add 808 (c1118 s h eq) (add 790 (c1117 s h eq) (add 895 (c388 s h eq) (add 916 (c310 s h eq) (add 850 (c291 s h eq) (add 832 (c372 s h eq) (add 1021 (c379 s h eq) (add 1033 (c381 s h eq) (add 844 (c373 s h eq) (add 940 (c378 s h eq) (add 1569 (c1479 s h eq) (add 874 (c423 s h eq) (add 802 (c812 s h eq) (add 898 (c1239 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1481 : Cut (present s) (2^509 ||| 2^845 ||| 2^1569) (2^724) := propagate (add 496 (c73 s h eq) (add 604 (c94 s h eq) (add 1492 (c187 s h eq) (add 721 (c122 s h eq) (add 586 (c89 s h eq) (add 700 (c115 s h eq) (add 1468 (c186 s h eq) (add 697 (c112 s h eq) (add 685 (c110 s h eq) (add 682 (c107 s h eq) (add 679 (c104 s h eq) (add 532 (c80 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 831 (c1480 s h eq) (add 1653 (c885 s h eq) (add 688 (c1255 s h eq) (add 508 (c782 s h eq) (add 490 (c1442 s h eq) (add 495 (c1476 s h eq) (add 447 (c1471 s h eq) (add 628 (c1101 s h eq) (add 592 (c1067 s h eq) (add 676 (c1 s h) (add 1605 (c1173 s h eq) (add 939 (c1459 s h eq) (add 855 (c1187 s h eq) (add 891 (c1327 s h eq) (add 849 (c364 s h eq) (add 801 (c267 s h eq) (add 1032 (c927 s h eq) (add 843 (c1245 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1482 : Cut (present s) (2^509 ||| 2^843 ||| 2^845) (2^724) := propagate (add 496 (c73 s h eq) (add 604 (c94 s h eq) (add 721 (c122 s h eq) (add 586 (c89 s h eq) (add 700 (c115 s h eq) (add 697 (c112 s h eq) (add 685 (c110 s h eq) (add 682 (c107 s h eq) (add 679 (c104 s h eq) (add 532 (c80 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 688 (c1255 s h eq) (add 508 (c782 s h eq) (add 490 (c1442 s h eq) (add 495 (c1476 s h eq) (add 447 (c1471 s h eq) (add 628 (c1101 s h eq) (add 592 (c1067 s h eq) (add 676 (c1 s h) (add 1605 (c1173 s h eq) (add 1581 (c521 s h eq) (add 1569 (c1481 s h eq) (add 1654 (c1436 s h eq) (add 892 (c1174 s h eq) (add 856 (c1188 s h eq) (add 1024 (c1147 s h eq) (add 826 (c1119 s h eq) (add 808 (c1118 s h eq) (add 790 (c1117 s h eq) (add 1582 (c998 s h eq) (add 895 (c388 s h eq) (add 1653 (c885 s h eq) (add 1606 (c1088 s h eq) (add 916 (c310 s h eq) (add 850 (c291 s h eq) (add 802 (c393 s h eq) (add 1021 (c401 s h eq) (add 832 (c395 s h eq) (add 844 (c396 s h eq) (add 898 (c399 s h eq) (add 940 (c400 s h eq) (add 1033 (c403 s h eq) (add 1570 (c1246 s h eq) (add 1599 (c567 s h eq) (add 1600 (c1019 s h eq) (add 874 (c4 s h) (add 1747 (c1159 s h eq) (add 1641 (c1244 s h eq) (add 1642 (c1249 s h eq) (add 1558 (c7 s h) (add 1557 (c6 s h) (add 0 (c1247 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1483 : Cut (present s) (2^509 ||| 2^845) (2^724) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 490 (c1442 s h eq) (add 1653 (c885 s h eq) (add 849 (c364 s h eq) (add 688 (c1255 s h eq) (add 508 (c782 s h eq) (add 801 (c267 s h eq) (add 495 (c1476 s h eq) (add 447 (c1471 s h eq) (add 1581 (c521 s h eq) (add 592 (c1067 s h eq) (add 628 (c1101 s h eq) (add 891 (c1327 s h eq) (add 676 (c1 s h) (add 1605 (c1173 s h eq) (add 855 (c1187 s h eq) (add 939 (c1459 s h eq) (add 831 (c1480 s h eq) (add 1569 (c1481 s h eq) (add 843 (c1482 s h eq) (add 1032 (c3 s h) (add 1641 (c728 s h eq) (add 0 (c1477 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1484 : Cut (present s) (2^724) (2^1606) := propagate (add 1576 (c189 s h eq) (add 1579 (c191 s h eq) (add 2350 (c248 s h eq) (add 1594 (c194 s h eq) (add 1603 (c196 s h eq) (add 2374 (c249 s h eq) (add 1738 (c219 s h eq) (add 1744 (c222 s h eq) (add 1750 (c225 s h eq) (add 1651 (c205 s h eq) (add 1648 (c203 s h eq) (add 1558 (c1306 s h eq) (add 1570 (c1307 s h eq) (add 1582 (c1308 s h eq) (add 1600 (c1309 s h eq) (add 1642 (c1311 s h eq) (add 1654 (c1312 s h eq) (add 1747 (c1313 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1485 : Cut (present s) (2^509 ||| 2^1747) 0 := propagate (add 1037 (c174 s h eq) (add 917 (c146 s h eq) (add 809 (c129 s h eq) (add 938 (c153 s h eq) (add 827 (c133 s h eq) (add 848 (c138 s h eq) (add 854 (c141 s h eq) (add 1013 (c169 s h eq) (add 989 (c162 s h eq) (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 831 (c1357 s h eq) (add 688 (c1255 s h eq) (add 508 (c782 s h eq) (add 1643 (c297 s h eq) (add 1583 (c277 s h eq) (add 1577 (c276 s h eq) (add 1034 (c274 s h eq) (add 801 (c267 s h eq) (add 490 (c259 s h eq) (add 1599 (c821 s h eq) (add 855 (c879 s h eq) (add 939 (c880 s h eq) (add 1569 (c882 s h eq) (add 1581 (c883 s h eq) (add 1571 (c887 s h eq) (add 1601 (c890 s h eq) (add 1649 (c892 s h eq) (add 1664 (c894 s h eq) (add 1667 (c895 s h eq) (add 1748 (c896 s h eq) (add 1790 (c897 s h eq) (add 941 (c912 s h eq) (add 592 (c1077 s h eq) (add 833 (c5 s h) (add 891 (c1327 s h eq) (add 1032 (c287 s h eq) (add 1595 (c293 s h eq) (add 1613 (c296 s h eq) (add 1655 (c299 s h eq) (add 628 (c1094 s h eq) (add 676 (c1 s h) (add 849 (c1120 s h eq) (add 1605 (c1173 s h eq) (add 1607 (c1175 s h eq) (add 1661 (c1176 s h eq) (add 843 (c3 s h) (add 1559 (c8 s h) (add 1653 (c301 s h eq) (add 1557 (c827 s h eq) (add 1641 (c1027 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1486 : Cut (present s) (2^509 ||| 2^843 ||| 2^1570) 0 := propagate (add 989 (c162 s h eq) (add 1013 (c169 s h eq) (add 2393 (c251 s h eq) (add 854 (c141 s h eq) (add 2387 (c250 s h eq) (add 848 (c138 s h eq) (add 827 (c133 s h eq) (add 938 (c153 s h eq) (add 809 (c129 s h eq) (add 917 (c146 s h eq) (add 1037 (c174 s h eq) (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 857 (c272 s h eq) (add 803 (c270 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 1034 (c274 s h eq) (add 893 (c273 s h eq) (add 851 (c271 s h eq) (add 941 (c901 s h eq) (add 833 (c5 s h) (add 628 (c1094 s h eq) (add 1033 (c314 s h eq) (add 1024 (c313 s h eq) (add 1021 (c312 s h eq) (add 856 (c292 s h eq) (add 832 (c290 s h eq) (add 808 (c289 s h eq) (add 688 (c1255 s h eq) (add 508 (c782 s h eq) (add 490 (c255 s h eq) (add 495 (c1476 s h eq) (add 874 (c1248 s h eq) (add 790 (c924 s h eq) (add 895 (c824 s h eq) (add 916 (c310 s h eq) (add 850 (c291 s h eq) (add 1653 (c301 s h eq) (add 844 (c303 s h eq) (add 940 (c311 s h eq) (add 826 (c808 s h eq) (add 892 (c1465 s h eq) (add 676 (c1174 s h eq) (add 592 (c1 s h) (add 447 (c1067 s h eq) (add 0 (c1457 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1487 : Cut (present s) (2^509 ||| 2^1570) 0 := propagate (add 1037 (c174 s h eq) (add 917 (c146 s h eq) (add 809 (c129 s h eq) (add 938 (c153 s h eq) (add 827 (c133 s h eq) (add 848 (c138 s h eq) (add 2387 (c250 s h eq) (add 854 (c141 s h eq) (add 2393 (c251 s h eq) (add 1013 (c169 s h eq) (add 989 (c162 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 831 (c1357 s h eq) (add 916 (c310 s h eq) (add 850 (c291 s h eq) (add 1034 (c274 s h eq) (add 801 (c267 s h eq) (add 802 (c813 s h eq) (add 895 (c824 s h eq) (add 898 (c829 s h eq) (add 891 (c846 s h eq) (add 941 (c901 s h eq) (add 790 (c924 s h eq) (add 874 (c1248 s h eq) (add 833 (c5 s h) (add 855 (c285 s h eq) (add 939 (c286 s h eq) (add 1032 (c287 s h eq) (add 808 (c289 s h eq) (add 832 (c290 s h eq) (add 856 (c292 s h eq) (add 1021 (c312 s h eq) (add 1024 (c313 s h eq) (add 1033 (c314 s h eq) (add 843 (c1486 s h eq) (add 849 (c3 s h) (add 844 (c704 s h eq) (add 826 (c835 s h eq) (add 892 (c839 s h eq) (add 940 (c842 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1488 : Cut (present s) (2^509 ||| 2^1654) 0 := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 831 (c1357 s h eq) (add 1643 (c297 s h eq) (add 1583 (c277 s h eq) (add 1577 (c276 s h eq) (add 801 (c267 s h eq) (add 1569 (c737 s h eq) (add 1581 (c738 s h eq) (add 1599 (c739 s h eq) (add 1605 (c740 s h eq) (add 1641 (c741 s h eq) (add 1653 (c742 s h eq) (add 1571 (c746 s h eq) (add 849 (c748 s h eq) (add 1032 (c749 s h eq) (add 1601 (c756 s h eq) (add 1607 (c757 s h eq) (add 1649 (c758 s h eq) (add 1655 (c759 s h eq) (add 1661 (c760 s h eq) (add 1664 (c761 s h eq) (add 1667 (c762 s h eq) (add 1790 (c764 s h eq) (add 939 (c1459 s h eq) (add 1557 (c6 s h) (add 843 (c752 s h eq) (add 1559 (c754 s h eq) (add 1595 (c755 s h eq) (add 1748 (c763 s h eq) (add 891 (c1388 s h eq) (add 1613 (c8 s h) (add 855 (c3 s h) (add 0 (c768 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1489 : Cut (present s) (2^509 ||| 2^855) 0 := propagate (add 1037 (c174 s h eq) (add 917 (c146 s h eq) (add 809 (c129 s h eq) (add 938 (c153 s h eq) (add 827 (c133 s h eq) (add 848 (c138 s h eq) (add 2387 (c250 s h eq) (add 854 (c141 s h eq) (add 2393 (c251 s h eq) (add 1013 (c169 s h eq) (add 989 (c162 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 1034 (c274 s h eq) (add 893 (c273 s h eq) (add 857 (c272 s h eq) (add 851 (c271 s h eq) (add 803 (c270 s h eq) (add 833 (c285 s h eq) (add 941 (c450 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1490 : Cut (present s) (2^509 ||| 2^849 ||| 2^1600) 0 := propagate (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1033 (c688 s h eq) (add 940 (c680 s h eq) (add 832 (c669 s h eq) (add 808 (c668 s h eq) (add 790 (c667 s h eq) (add 916 (c310 s h eq) (add 850 (c291 s h eq) (add 802 (c701 s h eq) (add 844 (c704 s h eq) (add 826 (c835 s h eq) (add 856 (c837 s h eq) (add 874 (c838 s h eq) (add 892 (c839 s h eq) (add 895 (c840 s h eq) (add 898 (c841 s h eq) (add 1021 (c843 s h eq) (add 1024 (c844 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1491 : Cut (present s) (2^509 ||| 2^891 ||| 2^1600) 0 := propagate (add 1037 (c174 s h eq) (add 917 (c146 s h eq) (add 809 (c129 s h eq) (add 938 (c153 s h eq) (add 827 (c133 s h eq) (add 848 (c138 s h eq) (add 2387 (c250 s h eq) (add 854 (c141 s h eq) (add 2393 (c251 s h eq) (add 1013 (c169 s h eq) (add 989 (c162 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 592 (c1073 s h eq) (add 591 (c679 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 688 (c1255 s h eq) (add 508 (c782 s h eq) (add 696 (c336 s h eq) (add 678 (c334 s h eq) (add 513 (c282 s h eq) (add 507 (c281 s h eq) (add 459 (c279 s h eq) (add 417 (c278 s h eq) (add 1034 (c274 s h eq) (add 893 (c273 s h eq) (add 857 (c272 s h eq) (add 851 (c271 s h eq) (add 803 (c270 s h eq) (add 495 (c427 s h eq) (add 941 (c451 s h eq) (add 628 (c1096 s h eq) (add 490 (c1327 s h eq) (add 833 (c5 s h) (add 531 (c1347 s h eq) (add 405 (c260 s h eq) (add 489 (c262 s h eq) (add 675 (c1415 s h eq) (add 723 (c1416 s h eq) (add 687 (c335 s h eq) (add 627 (c300 s h eq) (add 636 (c682 s h eq) (add 447 (c681 s h eq) (add 639 (c683 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1492 : Cut (present s) (2^490 ||| 2^509 ||| 2^833 ||| 2^1600) 0 := propagate (add 987 (c160 s h eq) (add 1011 (c167 s h eq) (add 852 (c139 s h eq) (add 846 (c136 s h eq) (add 825 (c132 s h eq) (add 1323 (c184 s h eq) (add 936 (c151 s h eq) (add 807 (c128 s h eq) (add 915 (c145 s h eq) (add 1035 (c172 s h eq) (add 1419 (c185 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 688 (c1255 s h eq) (add 592 (c1073 s h eq) (add 508 (c782 s h eq) (add 628 (c1094 s h eq) (add 531 (c1347 s h eq) (add 639 (c683 s h eq) (add 447 (c681 s h eq) (add 636 (c682 s h eq) (add 627 (c300 s h eq) (add 1653 (c666 s h eq) (add 1605 (c665 s h eq) (add 939 (c1459 s h eq) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 845 (c1483 s h eq) (add 831 (c1357 s h eq) (add 849 (c1490 s h eq) (add 855 (c1489 s h eq) (add 1032 (c872 s h eq) (add 801 (c267 s h eq) (add 891 (c1491 s h eq) (add 843 (c3 s h) (add 495 (c306 s h eq) (add 591 (c679 s h eq) (add 593 (c663 s h eq) (add 459 (c279 s h eq) (add 687 (c335 s h eq) (add 0 (c1419 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1493 : Cut (present s) (2^509 ||| 2^833 ||| 2^1600) 0 := propagate (add 987 (c160 s h eq) (add 1011 (c167 s h eq) (add 852 (c139 s h eq) (add 846 (c136 s h eq) (add 825 (c132 s h eq) (add 936 (c151 s h eq) (add 807 (c128 s h eq) (add 915 (c145 s h eq) (add 1035 (c172 s h eq) (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1653 (c666 s h eq) (add 1605 (c665 s h eq) (add 939 (c1459 s h eq) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 831 (c1357 s h eq) (add 849 (c1490 s h eq) (add 855 (c1489 s h eq) (add 1032 (c872 s h eq) (add 801 (c267 s h eq) (add 891 (c1491 s h eq) (add 843 (c3 s h) (add 495 (c306 s h eq) (add 592 (c1073 s h eq) (add 591 (c679 s h eq) (add 1599 (c664 s h eq) (add 688 (c1255 s h eq) (add 508 (c782 s h eq) (add 696 (c336 s h eq) (add 678 (c334 s h eq) (add 513 (c282 s h eq) (add 507 (c281 s h eq) (add 459 (c279 s h eq) (add 417 (c278 s h eq) (add 627 (c300 s h eq) (add 636 (c682 s h eq) (add 628 (c1094 s h eq) (add 447 (c681 s h eq) (add 639 (c683 s h eq) (add 531 (c1347 s h eq) (add 490 (c1492 s h eq) (add 676 (c1 s h) (add 1581 (c1122 s h eq) (add 675 (c1134 s h eq) (add 687 (c1135 s h eq) (add 723 (c1136 s h eq) (add 489 (c1170 s h eq) (add 405 (c0 s h) (add 1641 (c725 s h eq) (add 1569 (c987 s h eq) (add 1557 (c996 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1494 : Cut (present s) (2^509 ||| 2^1600) 0 := propagate (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 1037 (c174 s h eq) (add 917 (c146 s h eq) (add 809 (c129 s h eq) (add 938 (c153 s h eq) (add 827 (c133 s h eq) (add 848 (c138 s h eq) (add 2387 (c250 s h eq) (add 854 (c141 s h eq) (add 2393 (c251 s h eq) (add 1013 (c169 s h eq) (add 989 (c162 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 855 (c1489 s h eq) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 831 (c1357 s h eq) (add 916 (c310 s h eq) (add 850 (c291 s h eq) (add 1034 (c274 s h eq) (add 801 (c267 s h eq) (add 1605 (c665 s h eq) (add 1653 (c666 s h eq) (add 790 (c667 s h eq) (add 808 (c668 s h eq) (add 832 (c669 s h eq) (add 940 (c680 s h eq) (add 1033 (c688 s h eq) (add 1032 (c872 s h eq) (add 939 (c1459 s h eq) (add 849 (c1490 s h eq) (add 891 (c1491 s h eq) (add 843 (c3 s h) (add 833 (c1493 s h eq) (add 941 (c5 s h) (add 802 (c573 s h eq) (add 856 (c915 s h eq) (add 874 (c916 s h eq) (add 892 (c917 s h eq) (add 895 (c918 s h eq) (add 898 (c919 s h eq) (add 1021 (c921 s h eq) (add 1024 (c922 s h eq) (add 844 (c651 s h eq) (add 826 (c913 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1495 : Cut (present s) (2^509 ||| 2^843 ||| 2^941 ||| 2^1642) 0 := propagate (add 496 (c73 s h eq) (add 604 (c94 s h eq) (add 721 (c122 s h eq) (add 586 (c89 s h eq) (add 700 (c115 s h eq) (add 697 (c112 s h eq) (add 685 (c110 s h eq) (add 682 (c107 s h eq) (add 679 (c104 s h eq) (add 532 (c80 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 592 (c1075 s h eq) (add 688 (c1255 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 490 (c258 s h eq) (add 508 (c782 s h eq) (add 628 (c1099 s h eq) (add 676 (c1 s h) (add 826 (c1119 s h eq) (add 808 (c1118 s h eq) (add 1024 (c922 s h eq) (add 1021 (c921 s h eq) (add 940 (c920 s h eq) (add 898 (c919 s h eq) (add 895 (c918 s h eq) (add 892 (c917 s h eq) (add 874 (c916 s h eq) (add 856 (c915 s h eq) (add 832 (c914 s h eq) (add 790 (c926 s h eq) (add 802 (c820 s h eq) (add 916 (c310 s h eq) (add 850 (c291 s h eq) (add 1033 (c923 s h eq) (add 844 (c651 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1496 : Cut (present s) (2^509 ||| 2^941 ||| 2^1642) 0 := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 688 (c1255 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 592 (c1075 s h eq) (add 490 (c258 s h eq) (add 891 (c1327 s h eq) (add 1641 (c1003 s h eq) (add 855 (c1489 s h eq) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 845 (c1483 s h eq) (add 831 (c1357 s h eq) (add 508 (c782 s h eq) (add 801 (c267 s h eq) (add 849 (c449 s h eq) (add 939 (c452 s h eq) (add 1569 (c899 s h eq) (add 1581 (c900 s h eq) (add 628 (c1099 s h eq) (add 676 (c1 s h) (add 1605 (c1173 s h eq) (add 843 (c1495 s h eq) (add 1032 (c3 s h) (add 1653 (c930 s h eq) (add 0 (c1477 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1497 : Cut (present s) (2^509 ||| 2^639 ||| 2^1642) (2^1667 ||| 2^1569) := propagate (add 496 (c73 s h eq) (add 604 (c94 s h eq) (add 1492 (c187 s h eq) (add 721 (c122 s h eq) (add 586 (c89 s h eq) (add 700 (c115 s h eq) (add 1468 (c186 s h eq) (add 697 (c112 s h eq) (add 685 (c110 s h eq) (add 682 (c107 s h eq) (add 679 (c104 s h eq) (add 532 (c80 s h eq) (add 987 (c160 s h eq) (add 1011 (c167 s h eq) (add 852 (c139 s h eq) (add 846 (c136 s h eq) (add 825 (c132 s h eq) (add 1323 (c184 s h eq) (add 936 (c151 s h eq) (add 807 (c128 s h eq) (add 915 (c145 s h eq) (add 1035 (c172 s h eq) (add 1419 (c185 s h eq) (add 989 (c162 s h eq) (add 1013 (c169 s h eq) (add 2393 (c251 s h eq) (add 854 (c141 s h eq) (add 2387 (c250 s h eq) (add 848 (c138 s h eq) (add 827 (c133 s h eq) (add 938 (c153 s h eq) (add 809 (c129 s h eq) (add 917 (c146 s h eq) (add 1037 (c174 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 857 (c272 s h eq) (add 803 (c270 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 1034 (c274 s h eq) (add 893 (c273 s h eq) (add 851 (c271 s h eq) (add 941 (c1496 s h eq) (add 833 (c5 s h) (add 939 (c286 s h eq) (add 831 (c1357 s h eq) (add 688 (c1255 s h eq) (add 592 (c1075 s h eq) (add 490 (c258 s h eq) (add 891 (c1327 s h eq) (add 855 (c1489 s h eq) (add 1032 (c287 s h eq) (add 801 (c267 s h eq) (add 508 (c782 s h eq) (add 628 (c1094 s h eq) (add 676 (c1 s h) (add 849 (c1120 s h eq) (add 843 (c3 s h) (add 1653 (c301 s h eq) (add 1661 (c1176 s h eq) (add 1607 (c1175 s h eq) (add 1605 (c1173 s h eq) (add 1581 (c1122 s h eq) (add 1748 (c322 s h eq) (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1613 (c296 s h eq) (add 1601 (c294 s h eq) (add 1595 (c293 s h eq) (add 1641 (c1003 s h eq) (add 1643 (c297 s h eq) (add 1583 (c277 s h eq) (add 1577 (c276 s h eq) (add 1599 (c332 s h eq) (add 1664 (c420 s h eq) (add 1790 (c1026 s h eq) (add 1557 (c6 s h) (add 0 (c1467 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1498 : Cut (present s) (2^509 ||| 2^1642) (2^1667 ||| 2^1569) := propagate (add 496 (c73 s h eq) (add 604 (c94 s h eq) (add 1492 (c187 s h eq) (add 721 (c122 s h eq) (add 586 (c89 s h eq) (add 700 (c115 s h eq) (add 1468 (c186 s h eq) (add 697 (c112 s h eq) (add 685 (c110 s h eq) (add 682 (c107 s h eq) (add 679 (c104 s h eq) (add 532 (c80 s h eq) (add 987 (c160 s h eq) (add 1011 (c167 s h eq) (add 852 (c139 s h eq) (add 846 (c136 s h eq) (add 825 (c132 s h eq) (add 936 (c151 s h eq) (add 807 (c128 s h eq) (add 915 (c145 s h eq) (add 1035 (c172 s h eq) (add 989 (c162 s h eq) (add 1013 (c169 s h eq) (add 2393 (c251 s h eq) (add 854 (c141 s h eq) (add 2387 (c250 s h eq) (add 848 (c138 s h eq) (add 827 (c133 s h eq) (add 938 (c153 s h eq) (add 809 (c129 s h eq) (add 917 (c146 s h eq) (add 1037 (c174 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 857 (c272 s h eq) (add 803 (c270 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 1034 (c274 s h eq) (add 893 (c273 s h eq) (add 851 (c271 s h eq) (add 941 (c1496 s h eq) (add 833 (c5 s h) (add 939 (c286 s h eq) (add 831 (c1357 s h eq) (add 688 (c1255 s h eq) (add 592 (c1075 s h eq) (add 490 (c258 s h eq) (add 891 (c1327 s h eq) (add 855 (c1489 s h eq) (add 1032 (c287 s h eq) (add 801 (c267 s h eq) (add 508 (c782 s h eq) (add 628 (c1094 s h eq) (add 676 (c1 s h) (add 849 (c1120 s h eq) (add 843 (c3 s h) (add 1653 (c301 s h eq) (add 1661 (c1176 s h eq) (add 1607 (c1175 s h eq) (add 489 (c1170 s h eq) (add 1605 (c1173 s h eq) (add 723 (c1136 s h eq) (add 687 (c1135 s h eq) (add 675 (c1134 s h eq) (add 636 (c1133 s h eq) (add 591 (c1131 s h eq) (add 1581 (c1122 s h eq) (add 531 (c1347 s h eq) (add 1748 (c322 s h eq) (add 627 (c300 s h eq) (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1613 (c296 s h eq) (add 1601 (c294 s h eq) (add 1595 (c293 s h eq) (add 495 (c1476 s h eq) (add 1641 (c1003 s h eq) (add 405 (c993 s h eq) (add 696 (c336 s h eq) (add 678 (c334 s h eq) (add 1643 (c297 s h eq) (add 513 (c282 s h eq) (add 507 (c281 s h eq) (add 459 (c279 s h eq) (add 417 (c278 s h eq) (add 1583 (c277 s h eq) (add 1577 (c276 s h eq) (add 639 (c1497 s h eq) (add 447 (c0 s h) (add 1664 (c418 s h eq) (add 1599 (c328 s h eq) (add 1790 (c1012 s h eq) (add 1557 (c6 s h) (add 0 (c1467 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1499 : Cut (present s) (2^509 ||| 2^1642 ||| 2^1667) 0 := propagate (add 989 (c162 s h eq) (add 1013 (c169 s h eq) (add 2393 (c251 s h eq) (add 854 (c141 s h eq) (add 2387 (c250 s h eq) (add 848 (c138 s h eq) (add 827 (c133 s h eq) (add 938 (c153 s h eq) (add 809 (c129 s h eq) (add 917 (c146 s h eq) (add 1037 (c174 s h eq) (add 496 (c73 s h eq) (add 604 (c94 s h eq) (add 1492 (c187 s h eq) (add 721 (c122 s h eq) (add 586 (c89 s h eq) (add 700 (c115 s h eq) (add 1468 (c186 s h eq) (add 697 (c112 s h eq) (add 685 (c110 s h eq) (add 682 (c107 s h eq) (add 679 (c104 s h eq) (add 532 (c80 s h eq) (add 592 (c1075 s h eq) (add 688 (c1255 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 490 (c258 s h eq) (add 508 (c782 s h eq) (add 857 (c272 s h eq) (add 803 (c270 s h eq) (add 845 (c1483 s h eq) (add 1034 (c274 s h eq) (add 893 (c273 s h eq) (add 851 (c271 s h eq) (add 941 (c1496 s h eq) (add 833 (c5 s h) (add 628 (c1094 s h eq) (add 676 (c1 s h) (add 489 (c1170 s h eq) (add 723 (c1136 s h eq) (add 687 (c1135 s h eq) (add 675 (c1134 s h eq) (add 636 (c1133 s h eq) (add 591 (c1131 s h eq) (add 531 (c1347 s h eq) (add 627 (c300 s h eq) (add 495 (c1476 s h eq) (add 405 (c993 s h eq) (add 678 (c334 s h eq) (add 513 (c282 s h eq) (add 459 (c279 s h eq) (add 417 (c278 s h eq) (add 447 (c1177 s h eq) (add 639 (c1025 s h eq) (add 0 (c1418 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1500 : Cut (present s) (2^509 ||| 2^639 ||| 2^1642) 0 := propagate (add 989 (c162 s h eq) (add 1013 (c169 s h eq) (add 854 (c141 s h eq) (add 848 (c138 s h eq) (add 827 (c133 s h eq) (add 938 (c153 s h eq) (add 809 (c129 s h eq) (add 917 (c146 s h eq) (add 1037 (c174 s h eq) (add 496 (c73 s h eq) (add 604 (c94 s h eq) (add 1492 (c187 s h eq) (add 721 (c122 s h eq) (add 586 (c89 s h eq) (add 700 (c115 s h eq) (add 1468 (c186 s h eq) (add 697 (c112 s h eq) (add 685 (c110 s h eq) (add 682 (c107 s h eq) (add 679 (c104 s h eq) (add 532 (c80 s h eq) (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1667 (c1499 s h eq) (add 1569 (c1498 s h eq) (add 1559 (c1182 s h eq) (add 1571 (c1183 s h eq) (add 592 (c1075 s h eq) (add 688 (c1255 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 490 (c258 s h eq) (add 508 (c782 s h eq) (add 857 (c272 s h eq) (add 803 (c270 s h eq) (add 845 (c1483 s h eq) (add 1034 (c274 s h eq) (add 893 (c273 s h eq) (add 851 (c271 s h eq) (add 941 (c1496 s h eq) (add 833 (c5 s h) (add 628 (c1094 s h eq) (add 676 (c1 s h) (add 1661 (c1176 s h eq) (add 1607 (c1175 s h eq) (add 1748 (c322 s h eq) (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1613 (c296 s h eq) (add 1601 (c294 s h eq) (add 1595 (c293 s h eq) (add 1643 (c297 s h eq) (add 1583 (c277 s h eq) (add 1577 (c276 s h eq) (add 1664 (c420 s h eq) (add 1790 (c1026 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1501 : Cut (present s) (2^509 ||| 2^1642) 0 := propagate (add 1037 (c174 s h eq) (add 917 (c146 s h eq) (add 809 (c129 s h eq) (add 938 (c153 s h eq) (add 827 (c133 s h eq) (add 848 (c138 s h eq) (add 854 (c141 s h eq) (add 1013 (c169 s h eq) (add 989 (c162 s h eq) (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 688 (c1255 s h eq) (add 508 (c782 s h eq) (add 696 (c336 s h eq) (add 678 (c334 s h eq) (add 1643 (c297 s h eq) (add 513 (c282 s h eq) (add 507 (c281 s h eq) (add 459 (c279 s h eq) (add 417 (c278 s h eq) (add 1583 (c277 s h eq) (add 1577 (c276 s h eq) (add 1034 (c274 s h eq) (add 893 (c273 s h eq) (add 857 (c272 s h eq) (add 851 (c271 s h eq) (add 803 (c270 s h eq) (add 490 (c258 s h eq) (add 405 (c993 s h eq) (add 592 (c1075 s h eq) (add 495 (c1476 s h eq) (add 941 (c1496 s h eq) (add 833 (c5 s h) (add 1595 (c293 s h eq) (add 1601 (c294 s h eq) (add 1613 (c296 s h eq) (add 1649 (c298 s h eq) (add 1655 (c299 s h eq) (add 627 (c300 s h eq) (add 1748 (c322 s h eq) (add 628 (c1094 s h eq) (add 531 (c1347 s h eq) (add 676 (c1 s h) (add 591 (c1131 s h eq) (add 636 (c1133 s h eq) (add 675 (c1134 s h eq) (add 687 (c1135 s h eq) (add 723 (c1136 s h eq) (add 489 (c1170 s h eq) (add 1607 (c1175 s h eq) (add 1661 (c1176 s h eq) (add 1667 (c1499 s h eq) (add 1569 (c1498 s h eq) (add 1571 (c1183 s h eq) (add 1559 (c1182 s h eq) (add 639 (c1500 s h eq) (add 447 (c0 s h) (add 1664 (c418 s h eq) (add 1790 (c1012 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1502 : Cut (present s) (2^1558 ||| 2^1571) (2^1653 ||| 2^1605 ||| 2^1599 ||| 2^1557) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1581 (c263 s h eq) (add 1641 (c1004 s h eq) (add 1569 (c1183 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1503 : Cut (present s) (2^447 ||| 2^509 ||| 2^833 ||| 2^1558) 0 := propagate (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 628 (c1094 s h eq) (add 1748 (c322 s h eq) (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1613 (c296 s h eq) (add 1601 (c294 s h eq) (add 1595 (c293 s h eq) (add 1607 (c295 s h eq) (add 1605 (c275 s h eq) (add 1032 (c269 s h eq) (add 939 (c268 s h eq) (add 1581 (c263 s h eq) (add 855 (c1489 s h eq) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 831 (c1357 s h eq) (add 688 (c1255 s h eq) (add 508 (c782 s h eq) (add 1643 (c297 s h eq) (add 1583 (c277 s h eq) (add 1577 (c276 s h eq) (add 801 (c267 s h eq) (add 1664 (c418 s h eq) (add 849 (c519 s h eq) (add 592 (c1067 s h eq) (add 1559 (c1179 s h eq) (add 1557 (c579 s h eq) (add 1599 (c328 s h eq) (add 1790 (c1012 s h eq) (add 1667 (c1177 s h eq) (add 891 (c1388 s h eq) (add 843 (c3 s h) (add 1653 (c301 s h eq) (add 1571 (c1502 s h eq) (add 1661 (c8 s h) (add 1641 (c1009 s h eq) (add 676 (c1176 s h eq) (add 1569 (c6 s h) (add 490 (c1 s h) (add 0 (c254 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1504 : Cut (present s) (2^509) (2^676 ||| 2^628 ||| 2^490 ||| 2^447) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 688 (c1255 s h eq) (add 508 (c782 s h eq) (add 495 (c1476 s h eq) (add 592 (c1 s h) (add 1653 (c1072 s h eq) (add 0 (c1457 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1505 : Cut (present s) (2^490 ||| 2^509 ||| 2^833 ||| 2^1599) (2^591 ||| 2^447) := propagate (add 531 (c283 s h eq) (add 687 (c335 s h eq) (add 495 (c280 s h eq) (add 723 (c1416 s h eq) (add 675 (c1415 s h eq) (add 489 (c262 s h eq) (add 405 (c260 s h eq) (add 627 (c300 s h eq) (add 678 (c334 s h eq) (add 513 (c282 s h eq) (add 459 (c279 s h eq) (add 417 (c278 s h eq) (add 636 (c331 s h eq) (add 639 (c332 s h eq) (add 0 (c1418 s h eq) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1506 : Cut (present s) (2^509 ||| 2^833 ||| 2^1557 ||| 2^1558 ||| 2^1661) 0 := propagate (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 628 (c1094 s h eq) (add 447 (c1503 s h eq) (add 676 (c1176 s h eq) (add 490 (c1504 s h eq) (add 892 (c305 s h eq) (add 826 (c264 s h eq) (add 891 (c356 s h eq) (add 895 (c321 s h eq) (add 1033 (c314 s h eq) (add 1024 (c313 s h eq) (add 1021 (c312 s h eq) (add 856 (c292 s h eq) (add 832 (c290 s h eq) (add 808 (c289 s h eq) (add 790 (c288 s h eq) (add 1032 (c269 s h eq) (add 939 (c268 s h eq) (add 855 (c1489 s h eq) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 831 (c1357 s h eq) (add 916 (c310 s h eq) (add 850 (c291 s h eq) (add 801 (c267 s h eq) (add 849 (c342 s h eq) (add 874 (c308 s h eq) (add 940 (c548 s h eq) (add 898 (c309 s h eq) (add 802 (c307 s h eq) (add 843 (c3 s h) (add 844 (c4 s h) (add 0 (c303 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1507 : Cut (present s) (2^509 ||| 2^833 ||| 2^1558 ||| 2^1661) (2^1653) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1557 (c1506 s h eq) (add 628 (c1094 s h eq) (add 447 (c1503 s h eq) (add 676 (c1176 s h eq) (add 490 (c1504 s h eq) (add 1569 (c254 s h eq) (add 1641 (c1009 s h eq) (add 1605 (c275 s h eq) (add 1581 (c263 s h eq) (add 591 (c1383 s h eq) (add 1599 (c6 s h) (add 0 (c1505 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1508 : Cut (present s) (2^509 ||| 2^833 ||| 2^1558 ||| 2^1661) 0 := propagate (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 1032 (c269 s h eq) (add 939 (c268 s h eq) (add 855 (c1489 s h eq) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 831 (c1357 s h eq) (add 801 (c267 s h eq) (add 891 (c356 s h eq) (add 1653 (c1507 s h eq) (add 843 (c301 s h eq) (add 849 (c345 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1509 : Cut (present s) (2^509 ||| 2^1558 ||| 2^1653) 0 := propagate (add 1419 (c185 s h eq) (add 1035 (c172 s h eq) (add 915 (c145 s h eq) (add 807 (c128 s h eq) (add 936 (c151 s h eq) (add 1323 (c184 s h eq) (add 825 (c132 s h eq) (add 846 (c136 s h eq) (add 852 (c139 s h eq) (add 1011 (c167 s h eq) (add 987 (c160 s h eq) (add 1032 (c269 s h eq) (add 939 (c268 s h eq) (add 855 (c1489 s h eq) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 831 (c1357 s h eq) (add 801 (c267 s h eq) (add 843 (c301 s h eq) (add 849 (c345 s h eq) (add 891 (c350 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1510 : Cut (present s) (2^509 ||| 2^833 ||| 2^849) 0 := propagate (add 901 (c143 s h eq) (add 904 (c144 s h eq) (add 1036 (c173 s h eq) (add 1039 (c175 s h eq) (add 1042 (c176 s h eq) (add 1045 (c177 s h eq) (add 919 (c147 s h eq) (add 1048 (c178 s h eq) (add 922 (c148 s h eq) (add 925 (c149 s h eq) (add 928 (c150 s h eq) (add 1060 (c179 s h eq) (add 937 (c152 s h eq) (add 811 (c130 s h eq) (add 2350 (c248 s h eq) (add 814 (c131 s h eq) (add 943 (c154 s h eq) (add 946 (c155 s h eq) (add 949 (c156 s h eq) (add 952 (c157 s h eq) (add 1081 (c180 s h eq) (add 1468 (c186 s h eq) (add 1084 (c181 s h eq) (add 835 (c134 s h eq) (add 2374 (c249 s h eq) (add 838 (c135 s h eq) (add 970 (c158 s h eq) (add 847 (c137 s h eq) (add 976 (c159 s h eq) (add 1105 (c182 s h eq) (add 1492 (c187 s h eq) (add 1108 (c183 s h eq) (add 853 (c140 s h eq) (add 988 (c161 s h eq) (add 991 (c163 s h eq) (add 994 (c164 s h eq) (add 997 (c165 s h eq) (add 1000 (c166 s h eq) (add 880 (c142 s h eq) (add 1012 (c168 s h eq) (add 1015 (c170 s h eq) (add 1018 (c171 s h eq) (add 1033 (c314 s h eq) (add 1024 (c313 s h eq) (add 1021 (c312 s h eq) (add 856 (c292 s h eq) (add 832 (c290 s h eq) (add 808 (c289 s h eq) (add 790 (c288 s h eq) (add 916 (c310 s h eq) (add 850 (c291 s h eq) (add 802 (c701 s h eq) (add 844 (c704 s h eq) (add 826 (c835 s h eq) (add 874 (c838 s h eq) (add 892 (c839 s h eq) (add 895 (c840 s h eq) (add 898 (c841 s h eq) (add 940 (c842 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1511 : Cut (present s) (2^509 ||| 2^833 ||| 2^891 ||| 2^1558) 0 := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1661 (c1508 s h eq) (add 447 (c1503 s h eq) (add 628 (c1094 s h eq) (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1613 (c296 s h eq) (add 1595 (c293 s h eq) (add 1653 (c1509 s h eq) (add 1607 (c295 s h eq) (add 1605 (c275 s h eq) (add 1581 (c263 s h eq) (add 1643 (c297 s h eq) (add 1577 (c276 s h eq) (add 1569 (c347 s h eq) (add 1664 (c357 s h eq) (add 676 (c1167 s h eq) (add 1557 (c1466 s h eq) (add 490 (c1504 s h eq) (add 591 (c1383 s h eq) (add 1641 (c349 s h eq) (add 1599 (c1505 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1512 : Cut (present s) (2^1557 ||| 2^1558) (2^1661 ||| 2^1655 ||| 2^1649 ||| 2^1643 ||| 2^1613 ||| 2^1607 ||| 2^1595 ||| 2^1577) := propagate (add 1664 (c1466 s h eq) (add 0 (c1163 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1513 : Cut (present s) (2^509 ||| 2^833 ||| 2^1599 ||| 2^1664) (2^592 ||| 2^495 ||| 2^447) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 2133 (c245 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 2037 (c244 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 639 (c420 s h eq) (add 636 (c419 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 688 (c1255 s h eq) (add 628 (c1094 s h eq) (add 508 (c782 s h eq) (add 531 (c1347 s h eq) (add 627 (c300 s h eq) (add 696 (c336 s h eq) (add 678 (c334 s h eq) (add 513 (c282 s h eq) (add 507 (c281 s h eq) (add 459 (c279 s h eq) (add 417 (c278 s h eq) (add 405 (c327 s h eq) (add 591 (c330 s h eq) (add 723 (c337 s h eq) (add 490 (c1505 s h eq) (add 676 (c1 s h) (add 675 (c1134 s h eq) (add 687 (c1135 s h eq) (add 489 (c1170 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1514 : Cut (present s) (2^509 ||| 2^833 ||| 2^1558 ||| 2^1664) 0 := propagate (add 987 (c160 s h eq) (add 1011 (c167 s h eq) (add 852 (c139 s h eq) (add 846 (c136 s h eq) (add 825 (c132 s h eq) (add 1323 (c184 s h eq) (add 936 (c151 s h eq) (add 807 (c128 s h eq) (add 915 (c145 s h eq) (add 1035 (c172 s h eq) (add 1419 (c185 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 1661 (c1508 s h eq) (add 1643 (c297 s h eq) (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1607 (c295 s h eq) (add 1577 (c276 s h eq) (add 1595 (c293 s h eq) (add 1613 (c296 s h eq) (add 1557 (c1512 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 688 (c1255 s h eq) (add 628 (c1094 s h eq) (add 508 (c782 s h eq) (add 1653 (c1509 s h eq) (add 447 (c1503 s h eq) (add 939 (c268 s h eq) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 845 (c1483 s h eq) (add 831 (c1357 s h eq) (add 849 (c1510 s h eq) (add 855 (c1489 s h eq) (add 1032 (c269 s h eq) (add 801 (c267 s h eq) (add 891 (c1511 s h eq) (add 843 (c3 s h) (add 495 (c306 s h eq) (add 592 (c1457 s h eq) (add 531 (c1347 s h eq) (add 627 (c300 s h eq) (add 1605 (c275 s h eq) (add 1581 (c263 s h eq) (add 678 (c334 s h eq) (add 513 (c282 s h eq) (add 459 (c279 s h eq) (add 417 (c278 s h eq) (add 636 (c419 s h eq) (add 639 (c420 s h eq) (add 1641 (c1010 s h eq) (add 1599 (c1513 s h eq) (add 1569 (c6 s h) (add 490 (c254 s h eq) (add 489 (c975 s h eq) (add 405 (c987 s h eq) (add 676 (c1 s h) (add 591 (c1131 s h eq) (add 675 (c1134 s h eq) (add 687 (c1135 s h eq) (add 723 (c1136 s h eq) (add 0 (c1418 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1515 : Cut (present s) (2^509 ||| 2^833 ||| 2^1558 ||| 2^1569) (2^1667) := propagate (add 987 (c160 s h eq) (add 1011 (c167 s h eq) (add 852 (c139 s h eq) (add 846 (c136 s h eq) (add 825 (c132 s h eq) (add 1323 (c184 s h eq) (add 936 (c151 s h eq) (add 807 (c128 s h eq) (add 915 (c145 s h eq) (add 1035 (c172 s h eq) (add 1419 (c185 s h eq) (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1664 (c1514 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 688 (c1255 s h eq) (add 628 (c1094 s h eq) (add 508 (c782 s h eq) (add 1653 (c1509 s h eq) (add 447 (c1503 s h eq) (add 939 (c268 s h eq) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 845 (c1483 s h eq) (add 831 (c1357 s h eq) (add 849 (c1510 s h eq) (add 855 (c1489 s h eq) (add 1032 (c269 s h eq) (add 801 (c267 s h eq) (add 891 (c1511 s h eq) (add 843 (c3 s h) (add 495 (c306 s h eq) (add 592 (c1457 s h eq) (add 531 (c1347 s h eq) (add 1661 (c1508 s h eq) (add 1748 (c322 s h eq) (add 627 (c300 s h eq) (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1613 (c296 s h eq) (add 1601 (c294 s h eq) (add 1595 (c293 s h eq) (add 1607 (c295 s h eq) (add 678 (c334 s h eq) (add 1643 (c297 s h eq) (add 513 (c282 s h eq) (add 459 (c279 s h eq) (add 417 (c278 s h eq) (add 1583 (c277 s h eq) (add 1577 (c276 s h eq) (add 490 (c254 s h eq) (add 489 (c975 s h eq) (add 405 (c987 s h eq) (add 1571 (c1183 s h eq) (add 1559 (c1180 s h eq) (add 676 (c1 s h) (add 1790 (c8 s h) (add 591 (c1131 s h eq) (add 636 (c1133 s h eq) (add 675 (c1134 s h eq) (add 687 (c1135 s h eq) (add 723 (c1136 s h eq) (add 639 (c1026 s h eq) (add 0 (c1418 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1516 : Cut (present s) (2^405) (2^1653 ||| 2^1605 ||| 2^1581 ||| 2^1569 ||| 2^1557) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1599 (c327 s h eq) (add 1641 (c725 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1517 : Cut (present s) (2^509 ||| 2^639 ||| 2^833 ||| 2^1558) (2^1667) := propagate (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1793 (c1380 s h eq) (add 1796 (c237 s h eq) (add 1670 (c207 s h eq) (add 1799 (c238 s h eq) (add 1673 (c208 s h eq) (add 1676 (c209 s h eq) (add 1679 (c210 s h eq) (add 1685 (c211 s h eq) (add 1688 (c212 s h eq) (add 1691 (c213 s h eq) (add 1694 (c214 s h eq) (add 1697 (c215 s h eq) (add 1700 (c216 s h eq) (add 1829 (c239 s h eq) (add 1703 (c217 s h eq) (add 1832 (c240 s h eq) (add 2219 (c246 s h eq) (add 1835 (c241 s h eq) (add 1580 (c192 s h eq) (add 1838 (c242 s h eq) (add 2225 (c247 s h eq) (add 1841 (c243 s h eq) (add 1604 (c197 s h eq) (add 1739 (c220 s h eq) (add 1616 (c198 s h eq) (add 1745 (c223 s h eq) (add 2387 (c250 s h eq) (add 1619 (c199 s h eq) (add 1622 (c200 s h eq) (add 1751 (c226 s h eq) (add 2393 (c251 s h eq) (add 1625 (c201 s h eq) (add 1757 (c227 s h eq) (add 1760 (c228 s h eq) (add 1763 (c229 s h eq) (add 1766 (c230 s h eq) (add 1769 (c231 s h eq) (add 1772 (c232 s h eq) (add 1775 (c233 s h eq) (add 1652 (c206 s h eq) (add 1781 (c234 s h eq) (add 1784 (c235 s h eq) (add 1787 (c236 s h eq) (add 1569 (c1515 s h eq) (add 1664 (c1514 s h eq) (add 1661 (c1508 s h eq) (add 1643 (c297 s h eq) (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1607 (c295 s h eq) (add 1577 (c276 s h eq) (add 1595 (c293 s h eq) (add 1613 (c296 s h eq) (add 1557 (c1512 s h eq) (add 1748 (c322 s h eq) (add 1601 (c294 s h eq) (add 1653 (c1509 s h eq) (add 1605 (c275 s h eq) (add 1581 (c263 s h eq) (add 1583 (c277 s h eq) (add 1599 (c332 s h eq) (add 1790 (c1026 s h eq) (add 1571 (c1502 s h eq) (add 1641 (c6 s h) (add 1559 (c8 s h) (add 0 (c363 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1518 : Cut (present s) (2^509 ||| 2^675) (2^628 ||| 2^592) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 688 (c1255 s h eq) (add 508 (c782 s h eq) (add 490 (c333 s h eq) (add 676 (c1134 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1519 : Cut (present s) (2^509 ||| 2^723) (2^628 ||| 2^447) := propagate (add 676 (c1136 s h eq) (add 490 (c392 s h eq) (add 0 (c1504 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1520 : Cut (present s) (2^489 ||| 2^509) (2^628 ||| 2^592) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 688 (c1255 s h eq) (add 508 (c782 s h eq) (add 490 (c262 s h eq) (add 676 (c1170 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1521 : Cut (present s) (2^509 ||| 2^687) (2^628 ||| 2^592) := propagate (add 532 (c80 s h eq) (add 679 (c104 s h eq) (add 682 (c107 s h eq) (add 685 (c110 s h eq) (add 697 (c112 s h eq) (add 1468 (c186 s h eq) (add 700 (c115 s h eq) (add 586 (c89 s h eq) (add 721 (c122 s h eq) (add 1492 (c187 s h eq) (add 604 (c94 s h eq) (add 496 (c73 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 688 (c1255 s h eq) (add 508 (c782 s h eq) (add 490 (c335 s h eq) (add 676 (c1135 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1522 : Cut (present s) (2^509 ||| 2^636 ||| 2^833 ||| 2^1558) (2^1569) := propagate (add 987 (c160 s h eq) (add 1011 (c167 s h eq) (add 852 (c139 s h eq) (add 846 (c136 s h eq) (add 825 (c132 s h eq) (add 1323 (c184 s h eq) (add 936 (c151 s h eq) (add 807 (c128 s h eq) (add 915 (c145 s h eq) (add 1035 (c172 s h eq) (add 1419 (c185 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 1661 (c1508 s h eq) (add 1643 (c297 s h eq) (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1607 (c295 s h eq) (add 1577 (c276 s h eq) (add 1595 (c293 s h eq) (add 1613 (c296 s h eq) (add 1557 (c1512 s h eq) (add 939 (c268 s h eq) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 831 (c1357 s h eq) (add 849 (c1510 s h eq) (add 855 (c1489 s h eq) (add 1032 (c269 s h eq) (add 801 (c267 s h eq) (add 891 (c1511 s h eq) (add 843 (c3 s h) (add 844 (c303 s h eq) (add 940 (c311 s h eq) (add 447 (c1503 s h eq) (add 628 (c1094 s h eq) (add 1033 (c314 s h eq) (add 1024 (c313 s h eq) (add 1021 (c312 s h eq) (add 856 (c292 s h eq) (add 832 (c290 s h eq) (add 808 (c289 s h eq) (add 1653 (c1509 s h eq) (add 1605 (c275 s h eq) (add 1581 (c263 s h eq) (add 916 (c310 s h eq) (add 850 (c291 s h eq) (add 895 (c389 s h eq) (add 676 (c1133 s h eq) (add 1599 (c331 s h eq) (add 490 (c1504 s h eq) (add 1641 (c6 s h) (add 802 (c339 s h eq) (add 898 (c341 s h eq) (add 0 (c1440 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1523 : Cut (present s) (2^509 ||| 2^833 ||| 2^1558) (2^1667) := propagate (add 987 (c160 s h eq) (add 1011 (c167 s h eq) (add 852 (c139 s h eq) (add 846 (c136 s h eq) (add 825 (c132 s h eq) (add 936 (c151 s h eq) (add 807 (c128 s h eq) (add 915 (c145 s h eq) (add 1035 (c172 s h eq) (add 516 (c78 s h eq) (add 519 (c79 s h eq) (add 648 (c102 s h eq) (add 1419 (c185 s h eq) (add 651 (c103 s h eq) (add 534 (c82 s h eq) (add 537 (c83 s h eq) (add 540 (c84 s h eq) (add 543 (c85 s h eq) (add 423 (c71 s h eq) (add 552 (c86 s h eq) (add 681 (c106 s h eq) (add 1323 (c184 s h eq) (add 555 (c87 s h eq) (add 684 (c109 s h eq) (add 441 (c72 s h eq) (add 699 (c114 s h eq) (add 702 (c117 s h eq) (add 705 (c118 s h eq) (add 708 (c119 s h eq) (add 711 (c120 s h eq) (add 585 (c88 s h eq) (add 720 (c121 s h eq) (add 594 (c91 s h eq) (add 597 (c92 s h eq) (add 726 (c124 s h eq) (add 729 (c125 s h eq) (add 603 (c93 s h eq) (add 732 (c126 s h eq) (add 606 (c96 s h eq) (add 735 (c127 s h eq) (add 609 (c97 s h eq) (add 612 (c98 s h eq) (add 615 (c99 s h eq) (add 498 (c75 s h eq) (add 501 (c76 s h eq) (add 630 (c100 s h eq) (add 633 (c101 s h eq) (add 510 (c77 s h eq) (add 1575 (c188 s h eq) (add 1578 (c190 s h eq) (add 1593 (c193 s h eq) (add 1602 (c195 s h eq) (add 1737 (c218 s h eq) (add 1743 (c221 s h eq) (add 1746 (c1354 s h eq) (add 2133 (c245 s h eq) (add 1749 (c224 s h eq) (add 2037 (c244 s h eq) (add 1647 (c202 s h eq) (add 1650 (c204 s h eq) (add 628 (c1094 s h eq) (add 1653 (c1509 s h eq) (add 447 (c1503 s h eq) (add 939 (c268 s h eq) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 831 (c1357 s h eq) (add 849 (c1510 s h eq) (add 855 (c1489 s h eq) (add 1032 (c269 s h eq) (add 801 (c267 s h eq) (add 891 (c1511 s h eq) (add 843 (c3 s h) (add 495 (c306 s h eq) (add 592 (c1457 s h eq) (add 687 (c1521 s h eq) (add 489 (c1520 s h eq) (add 723 (c1519 s h eq) (add 675 (c1518 s h eq) (add 1661 (c1508 s h eq) (add 1643 (c297 s h eq) (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1607 (c295 s h eq) (add 1577 (c276 s h eq) (add 1595 (c293 s h eq) (add 1613 (c296 s h eq) (add 1557 (c1512 s h eq) (add 688 (c1255 s h eq) (add 508 (c782 s h eq) (add 531 (c1347 s h eq) (add 627 (c300 s h eq) (add 1605 (c275 s h eq) (add 1581 (c263 s h eq) (add 696 (c336 s h eq) (add 678 (c334 s h eq) (add 513 (c282 s h eq) (add 507 (c281 s h eq) (add 459 (c279 s h eq) (add 417 (c278 s h eq) (add 1569 (c1515 s h eq) (add 405 (c1516 s h eq) (add 639 (c1517 s h eq) (add 636 (c1522 s h eq) (add 591 (c0 s h) (add 1599 (c330 s h eq) (add 1641 (c733 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1524 : Cut (present s) (2^509 ||| 2^591) (2^1653 ||| 2^628 ||| 2^447) := propagate (add 676 (c1131 s h eq) (add 490 (c1383 s h eq) (add 0 (c1504 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1525 : Cut (present s) 0 44125218434217909548291120931456433638049815233557209405658685423499019061206016238738678326193923234583417487771133122334422773906506779171895142245354891340570837458730087852579046598553994375630327757130576326295552 := propagate (add 510 (c77 s h eq) (add 633 (c101 s h eq) (add 630 (c100 s h eq) (add 501 (c76 s h eq) (add 2037 (c244 s h eq) (add 498 (c75 s h eq) (add 615 (c99 s h eq) (add 612 (c98 s h eq) (add 609 (c97 s h eq) (add 735 (c127 s h eq) (add 606 (c96 s h eq) (add 732 (c126 s h eq) (add 603 (c93 s h eq) (add 729 (c125 s h eq) (add 726 (c124 s h eq) (add 597 (c92 s h eq) (add 2133 (c245 s h eq) (add 594 (c91 s h eq) (add 720 (c121 s h eq) (add 585 (c88 s h eq) (add 711 (c120 s h eq) (add 708 (c119 s h eq) (add 705 (c118 s h eq) (add 702 (c117 s h eq) (add 699 (c114 s h eq) (add 441 (c72 s h eq) (add 684 (c109 s h eq) (add 555 (c87 s h eq) (add 1323 (c184 s h eq) (add 681 (c106 s h eq) (add 552 (c86 s h eq) (add 423 (c71 s h eq) (add 543 (c85 s h eq) (add 540 (c84 s h eq) (add 537 (c83 s h eq) (add 534 (c82 s h eq) (add 651 (c103 s h eq) (add 1419 (c185 s h eq) (add 648 (c102 s h eq) (add 519 (c79 s h eq) (add 516 (c78 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1526 : Cut (present s) 0 (2^724 ||| 2^688 ||| 2^676 ||| 2^628 ||| 2^592 ||| 2^508 ||| 2^490) := propagate (add 496 (c73 s h eq) (add 604 (c94 s h eq) (add 1492 (c187 s h eq) (add 721 (c122 s h eq) (add 586 (c89 s h eq) (add 700 (c115 s h eq) (add 1468 (c186 s h eq) (add 697 (c112 s h eq) (add 685 (c110 s h eq) (add 682 (c107 s h eq) (add 679 (c104 s h eq) (add 532 (c80 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1527 : Cut (present s) 0 (2^725 ||| 2^677 ||| 2^593 ||| 2^509 ||| 2^491) := propagate (add 497 (c74 s h eq) (add 629 (c1382 s h eq) (add 605 (c95 s h eq) (add 722 (c123 s h eq) (add 587 (c90 s h eq) (add 701 (c116 s h eq) (add 698 (c113 s h eq) (add 689 (c1338 s h eq) (add 2225 (c247 s h eq) (add 686 (c111 s h eq) (add 683 (c108 s h eq) (add 2219 (c246 s h eq) (add 680 (c105 s h eq) (add 533 (c81 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1528 : Cut (present s) 0 (2^1032 ||| 2^939 ||| 2^891 ||| 2^855 ||| 2^849 ||| 2^843 ||| 2^831 ||| 2^801) := propagate (add 987 (c160 s h eq) (add 1011 (c167 s h eq) (add 852 (c139 s h eq) (add 846 (c136 s h eq) (add 825 (c132 s h eq) (add 1323 (c184 s h eq) (add 936 (c151 s h eq) (add 807 (c128 s h eq) (add 915 (c145 s h eq) (add 1035 (c172 s h eq) (add 1419 (c185 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1529 : Cut (present s) 0 92244128982622585015359972611655687875717964498500580178269633140489544404235918487150476185346190259742716624103153038904428293821829177957679615240606272498200570471985010397134251832398724255531908048217904630369093188745265486386549278056041702841877527089647646319677914052448367581549637190399589911363584 := propagate (add 1018 (c171 s h eq) (add 1015 (c170 s h eq) (add 1012 (c168 s h eq) (add 880 (c142 s h eq) (add 1000 (c166 s h eq) (add 997 (c165 s h eq) (add 994 (c164 s h eq) (add 991 (c163 s h eq) (add 988 (c161 s h eq) (add 853 (c140 s h eq) (add 1108 (c183 s h eq) (add 1492 (c187 s h eq) (add 1105 (c182 s h eq) (add 976 (c159 s h eq) (add 847 (c137 s h eq) (add 970 (c158 s h eq) (add 838 (c135 s h eq) (add 2374 (c249 s h eq) (add 835 (c134 s h eq) (add 1084 (c181 s h eq) (add 1468 (c186 s h eq) (add 1081 (c180 s h eq) (add 952 (c157 s h eq) (add 949 (c156 s h eq) (add 946 (c155 s h eq) (add 943 (c154 s h eq) (add 814 (c131 s h eq) (add 2350 (c248 s h eq) (add 811 (c130 s h eq) (add 937 (c152 s h eq) (add 1060 (c179 s h eq) (add 928 (c150 s h eq) (add 925 (c149 s h eq) (add 922 (c148 s h eq) (add 1048 (c178 s h eq) (add 919 (c147 s h eq) (add 1045 (c177 s h eq) (add 1042 (c176 s h eq) (add 1039 (c175 s h eq) (add 1036 (c173 s h eq) (add 904 (c144 s h eq) (add 901 (c143 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1530 : Cut (present s) 0 (2^1034 ||| 2^941 ||| 2^893 ||| 2^857 ||| 2^851 ||| 2^845 ||| 2^833 ||| 2^803) := propagate (add 989 (c162 s h eq) (add 1013 (c169 s h eq) (add 2393 (c251 s h eq) (add 854 (c141 s h eq) (add 2387 (c250 s h eq) (add 848 (c138 s h eq) (add 827 (c133 s h eq) (add 938 (c153 s h eq) (add 809 (c129 s h eq) (add 917 (c146 s h eq) (add 1037 (c174 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1531 : Cut (present s) 0 (2^1653 ||| 2^1641 ||| 2^1605 ||| 2^1599 ||| 2^1581 ||| 2^1569 ||| 2^1557) := propagate (add 1650 (c204 s h eq) (add 1647 (c202 s h eq) (add 2037 (c244 s h eq) (add 1749 (c224 s h eq) (add 2133 (c245 s h eq) (add 1746 (c1354 s h eq) (add 1743 (c221 s h eq) (add 1737 (c218 s h eq) (add 1602 (c195 s h eq) (add 1593 (c193 s h eq) (add 1578 (c190 s h eq) (add 1575 (c188 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1532 : Cut (present s) 0 (2^1747 ||| 2^1654 ||| 2^1642 ||| 2^1606 ||| 2^1600 ||| 2^1582 ||| 2^1570 ||| 2^1558) := propagate (add 1648 (c203 s h eq) (add 1651 (c205 s h eq) (add 1750 (c225 s h eq) (add 1744 (c222 s h eq) (add 1738 (c219 s h eq) (add 2374 (c249 s h eq) (add 1603 (c196 s h eq) (add 1594 (c194 s h eq) (add 2350 (c248 s h eq) (add 1579 (c191 s h eq) (add 1576 (c189 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1533 : Cut (present s) 0 69773777906978958822287934461590917559180414193058958112716548372045278353901250912804783094455538166008518516198387248399723030635931014945245485554296679651707520155455004693065669958670644719113180539160274663623370928996879201477041932396434992738014805835586864866660442904541754820242036933064528905087468505416831797427957767657629063784369554581830991784098225077970734790061379627447458727678054257575044396408672833968111500479961281893752482284436111246508947780229331155939270333441713457759280301412797355244230118162426757120 := propagate (add 1787 (c236 s h eq) (add 1784 (c235 s h eq) (add 1781 (c234 s h eq) (add 1652 (c206 s h eq) (add 1775 (c233 s h eq) (add 1772 (c232 s h eq) (add 1769 (c231 s h eq) (add 1766 (c230 s h eq) (add 1763 (c229 s h eq) (add 1760 (c228 s h eq) (add 1757 (c227 s h eq) (add 1625 (c201 s h eq) (add 2393 (c251 s h eq) (add 1751 (c226 s h eq) (add 1622 (c200 s h eq) (add 1619 (c199 s h eq) (add 2387 (c250 s h eq) (add 1745 (c223 s h eq) (add 1616 (c198 s h eq) (add 1739 (c220 s h eq) (add 1604 (c197 s h eq) (add 1841 (c243 s h eq) (add 2225 (c247 s h eq) (add 1838 (c242 s h eq) (add 1580 (c192 s h eq) (add 1835 (c241 s h eq) (add 2219 (c246 s h eq) (add 1832 (c240 s h eq) (add 1703 (c217 s h eq) (add 1829 (c239 s h eq) (add 1700 (c216 s h eq) (add 1697 (c215 s h eq) (add 1694 (c214 s h eq) (add 1691 (c213 s h eq) (add 1688 (c212 s h eq) (add 1685 (c211 s h eq) (add 1679 (c210 s h eq) (add 1676 (c209 s h eq) (add 1673 (c208 s h eq) (add 1799 (c238 s h eq) (add 1670 (c207 s h eq) (add 1796 (c237 s h eq) (add 1793 (c1380 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1534 : Cut (present s) 0 2239744759162674833255179955957548219987600997250056427545536688521296713795672166940918863603461325824 := propagate (add 352 (c68 s h eq) (add 349 (c67 s h eq) (add 346 (c66 s h eq) (add 343 (c65 s h eq) (add 355 (c69 s h eq) (add 337 (c64 s h eq) (add 334 (c63 s h eq) (add 331 (c62 s h eq) (add 328 (c61 s h eq) (add 325 (c60 s h eq) (add 322 (c59 s h eq) (add 319 (c58 s h eq) (add 316 (c57 s h eq) (add 358 (c70 s h eq) (add 310 (c56 s h eq) (add 298 (c55 s h eq) (add 292 (c54 s h eq) (add 280 (c53 s h eq) (add 277 (c52 s h eq) (add 274 (c51 s h eq) (add 271 (c50 s h eq) (add 268 (c49 s h eq) (add 262 (c48 s h eq) (add 259 (c47 s h eq) (add 250 (c46 s h eq) (add 247 (c45 s h eq) (add 244 (c44 s h eq) (add 238 (c43 s h eq) (add 235 (c42 s h eq) (add 232 (c41 s h eq) (add 229 (c40 s h eq) (add 226 (c39 s h eq) (add 223 (c38 s h eq) (add 220 (c37 s h eq) (add 214 (c36 s h eq) (add 208 (c35 s h eq) (add 202 (c34 s h eq) (add 196 (c33 s h eq) (add 184 (c32 s h eq) (add 181 (c31 s h eq) (add 178 (c30 s h eq) (add 175 (c29 s h eq) (add 169 (c28 s h eq) (add 166 (c27 s h eq) (add 163 (c26 s h eq) (add 160 (c25 s h eq) (add 157 (c24 s h eq) (add 154 (c23 s h eq) (add 151 (c22 s h eq) (add 145 (c21 s h eq) (add 142 (c20 s h eq) (add 139 (c19 s h eq) (add 136 (c18 s h eq) (add 133 (c17 s h eq) (add 109 (c16 s h eq) (add 85 (c15 s h eq) (add 79 (c14 s h eq) (add 67 (c13 s h eq) (add 55 (c12 s h eq) (add 43 (c11 s h eq) (add 37 (c10 s h eq) (add 0 (c9 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1535 : Cut (present s) (2^405) (2^1653 ||| 2^1605 ||| 2^1581 ||| 2^1557) := propagate (add 1569 (c987 s h eq) (add 0 (c1516 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1536 : Cut (present s) (2^509 ||| 2^833 ||| 2^1558) 0 := propagate (add 1653 (c1509 s h eq) (add 1607 (c295 s h eq) (add 1605 (c275 s h eq) (add 1032 (c269 s h eq) (add 939 (c268 s h eq) (add 1581 (c263 s h eq) (add 855 (c1489 s h eq) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 831 (c1357 s h eq) (add 688 (c1255 s h eq) (add 508 (c782 s h eq) (add 696 (c336 s h eq) (add 678 (c334 s h eq) (add 1643 (c297 s h eq) (add 513 (c282 s h eq) (add 507 (c281 s h eq) (add 459 (c279 s h eq) (add 417 (c278 s h eq) (add 1577 (c276 s h eq) (add 801 (c267 s h eq) (add 1595 (c293 s h eq) (add 1613 (c296 s h eq) (add 1649 (c298 s h eq) (add 1655 (c299 s h eq) (add 627 (c300 s h eq) (add 628 (c1094 s h eq) (add 447 (c1503 s h eq) (add 1661 (c1508 s h eq) (add 849 (c1510 s h eq) (add 891 (c1511 s h eq) (add 843 (c1528 s h eq) (add 495 (c306 s h eq) (add 592 (c1457 s h eq) (add 531 (c1347 s h eq) (add 1557 (c1512 s h eq) (add 675 (c1518 s h eq) (add 723 (c1519 s h eq) (add 489 (c1520 s h eq) (add 687 (c1521 s h eq) (add 1667 (c1523 s h eq) (add 639 (c1025 s h eq) (add 591 (c1524 s h eq) (add 405 (c1535 s h eq) (add 636 (c1525 s h eq) (add 676 (c1133 s h eq) (add 1569 (c1522 s h eq) (add 490 (c1504 s h eq) (add 0 (c254 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1537 : Cut (present s) (2^509 ||| 2^1558) 0 := propagate (add 855 (c1489 s h eq) (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 831 (c1357 s h eq) (add 1034 (c274 s h eq) (add 801 (c267 s h eq) (add 939 (c268 s h eq) (add 1032 (c269 s h eq) (add 833 (c1536 s h eq) (add 941 (c1530 s h eq) (add 849 (c449 s h eq) (add 891 (c451 s h eq) (add 843 (c448 s h eq) (add 0 (c1528 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1538 : Cut (present s) (2^509) 0 := propagate (add 803 (c270 s h eq) (add 851 (c271 s h eq) (add 857 (c272 s h eq) (add 893 (c273 s h eq) (add 1034 (c274 s h eq) (add 1606 (c1088 s h eq) (add 724 (c1484 s h eq) (add 845 (c1483 s h eq) (add 1747 (c1485 s h eq) (add 1570 (c1487 s h eq) (add 1654 (c1488 s h eq) (add 1600 (c1494 s h eq) (add 1642 (c1501 s h eq) (add 1558 (c1537 s h eq) (add 1582 (c1532 s h eq) (add 490 (c256 s h eq) (add 941 (c902 s h eq) (add 447 (c998 s h eq) (add 676 (c1168 s h eq) (add 833 (c1530 s h eq) (add 628 (c1504 s h eq) (add 0 (c1094 s h eq) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1539 : Cut (present s) (2^1582) (2^628) := propagate (add 509 (c1538 s h eq) (add 508 (c786 s h eq) (add 491 (c799 s h eq) (add 677 (c981 s h eq) (add 725 (c1038 s h eq) (add 688 (c1263 s h eq) (add 724 (c1308 s h eq) (add 592 (c1348 s h eq) (add 593 (c1527 s h eq) (add 0 (c1062 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1540 : Cut (present s) (2^592) (2^1582 ||| 2^1558) := propagate (add 509 (c1538 s h eq) (add 593 (c1062 s h eq) (add 677 (c1064 s h eq) (add 725 (c1065 s h eq) (add 1600 (c1073 s h eq) (add 1606 (c1074 s h eq) (add 1642 (c1075 s h eq) (add 1654 (c1076 s h eq) (add 1747 (c1077 s h eq) (add 491 (c1527 s h eq) (add 1570 (c1532 s h eq) (add 0 (c798 s h eq) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1541 : Cut (present s) (2^833 ||| 2^1653) (2^849) := propagate (add 1032 (c287 s h eq) (add 939 (c286 s h eq) (add 855 (c285 s h eq) (add 831 (c284 s h eq) (add 843 (c301 s h eq) (add 891 (c350 s h eq) (add 801 (c528 s h eq) (add 0 (c1528 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1542 : Cut (present s) (2^491 ||| 2^801 ||| 2^833) (2^1653 ||| 2^1642 ||| 2^1641 ||| 2^1606 ||| 2^1605 ||| 2^1600 ||| 2^1581 ||| 2^1577 ||| 2^1558) := propagate (add 1570 (c798 s h eq) (add 1569 (c797 s h eq) (add 628 (c1094 s h eq) (add 1582 (c1539 s h eq) (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1613 (c296 s h eq) (add 1571 (c533 s h eq) (add 1664 (c538 s h eq) (add 1654 (c735 s h eq) (add 1747 (c1532 s h eq) (add 1599 (c821 s h eq) (add 1557 (c1446 s h eq) (add 0 (c1531 s h eq) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1543 : Cut (present s) (2^1599) (2^1642 ||| 2^1606 ||| 2^1600 ||| 2^1582 ||| 2^1570 ||| 2^1558) := propagate (add 1654 (c739 s h eq) (add 1747 (c821 s h eq) (add 0 (c1532 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1544 : Cut (present s) (2^491 ||| 2^833 ||| 2^1557 ||| 2^1747) (2^1577 ||| 2^1571) := propagate (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1613 (c296 s h eq) (add 1664 (c894 s h eq) (add 0 (c1446 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1545 : Cut (present s) (2^491 ||| 2^833 ||| 2^891 ||| 2^1557) (2^1642 ||| 2^1606 ||| 2^1600 ||| 2^1577 ||| 2^1558 ||| 2^874 ||| 2^826) := propagate (add 1570 (c798 s h eq) (add 628 (c1094 s h eq) (add 1582 (c1539 s h eq) (add 1033 (c314 s h eq) (add 1024 (c313 s h eq) (add 1021 (c312 s h eq) (add 856 (c292 s h eq) (add 832 (c290 s h eq) (add 808 (c289 s h eq) (add 790 (c288 s h eq) (add 1571 (c353 s h eq) (add 850 (c431 s h eq) (add 892 (c434 s h eq) (add 895 (c435 s h eq) (add 898 (c436 s h eq) (add 916 (c437 s h eq) (add 940 (c438 s h eq) (add 1747 (c1544 s h eq) (add 1654 (c1532 s h eq) (add 802 (c743 s h eq) (add 844 (c745 s h eq) (add 0 (c1529 s h eq) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1546 : Cut (present s) (2^491 ||| 2^833) (2^1642 ||| 2^1641 ||| 2^1606 ||| 2^1605 ||| 2^1600 ||| 2^1581 ||| 2^1577 ||| 2^1558 ||| 2^874 ||| 2^849 ||| 2^826) := propagate (add 1653 (c1541 s h eq) (add 1570 (c798 s h eq) (add 1569 (c797 s h eq) (add 628 (c1094 s h eq) (add 1582 (c1539 s h eq) (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1613 (c296 s h eq) (add 1032 (c287 s h eq) (add 939 (c286 s h eq) (add 855 (c285 s h eq) (add 831 (c284 s h eq) (add 801 (c1542 s h eq) (add 1599 (c1543 s h eq) (add 1557 (c1531 s h eq) (add 891 (c1545 s h eq) (add 843 (c1528 s h eq) (add 1654 (c752 s h eq) (add 1747 (c1532 s h eq) (add 1571 (c887 s h eq) (add 1664 (c894 s h eq) (add 0 (c1446 s h eq) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1547 : Cut (present s) (2^491 ||| 2^833) (2^1558 ||| 2^724 ||| 2^688 ||| 2^508) := propagate (add 628 (c1094 s h eq) (add 1582 (c1539 s h eq) (add 592 (c1540 s h eq) (add 627 (c300 s h eq) (add 1032 (c287 s h eq) (add 939 (c286 s h eq) (add 855 (c285 s h eq) (add 831 (c284 s h eq) (add 490 (c252 s h eq) (add 405 (c802 s h eq) (add 417 (c803 s h eq) (add 489 (c804 s h eq) (add 513 (c806 s h eq) (add 678 (c859 s h eq) (add 696 (c860 s h eq) (add 495 (c1476 s h eq) (add 676 (c1526 s h eq) (add 826 (c1119 s h eq) (add 849 (c1120 s h eq) (add 1581 (c1122 s h eq) (add 1606 (c1124 s h eq) (add 1577 (c1126 s h eq) (add 591 (c1131 s h eq) (add 636 (c1133 s h eq) (add 675 (c1134 s h eq) (add 687 (c1135 s h eq) (add 723 (c1136 s h eq) (add 1642 (c1125 s h eq) (add 1641 (c1123 s h eq) (add 531 (c1130 s h eq) (add 507 (c1129 s h eq) (add 874 (c1153 s h eq) (add 1605 (c1451 s h eq) (add 1600 (c1546 s h eq) (add 447 (c681 s h eq) (add 639 (c683 s h eq) (add 459 (c1525 s h eq) (add 891 (c426 s h eq) (add 801 (c585 s h eq) (add 843 (c707 s h eq) (add 0 (c1528 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1548 : Cut (present s) (2^676) (2^593 ||| 2^491) := propagate (add 509 (c1538 s h eq) (add 677 (c1115 s h eq) (add 725 (c1116 s h eq) (add 0 (c1527 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1549 : Cut (present s) (2^490 ||| 2^833 ||| 2^1600) (2^849 ||| 2^636 ||| 2^593 ||| 2^591 ||| 2^495) := propagate (add 687 (c1421 s h eq) (add 531 (c1420 s h eq) (add 627 (c300 s h eq) (add 1032 (c287 s h eq) (add 939 (c286 s h eq) (add 855 (c285 s h eq) (add 831 (c284 s h eq) (add 447 (c681 s h eq) (add 639 (c683 s h eq) (add 459 (c1419 s h eq) (add 891 (c426 s h eq) (add 801 (c585 s h eq) (add 843 (c707 s h eq) (add 0 (c1528 s h eq) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1550 : Cut (present s) (2^833) (2^1558 ||| 2^724 ||| 2^688 ||| 2^593 ||| 2^508) := propagate (add 509 (c1538 s h eq) (add 491 (c1547 s h eq) (add 628 (c1094 s h eq) (add 1582 (c1539 s h eq) (add 592 (c1540 s h eq) (add 1033 (c314 s h eq) (add 1024 (c313 s h eq) (add 1021 (c312 s h eq) (add 856 (c292 s h eq) (add 832 (c290 s h eq) (add 808 (c289 s h eq) (add 790 (c288 s h eq) (add 676 (c1548 s h eq) (add 490 (c1526 s h eq) (add 725 (c253 s h eq) (add 1570 (c255 s h eq) (add 1606 (c257 s h eq) (add 1642 (c258 s h eq) (add 1747 (c259 s h eq) (add 826 (c264 s h eq) (add 892 (c305 s h eq) (add 850 (c499 s h eq) (add 677 (c1527 s h eq) (add 849 (c489 s h eq) (add 591 (c511 s h eq) (add 636 (c513 s h eq) (add 874 (c501 s h eq) (add 495 (c508 s h eq) (add 1600 (c1549 s h eq) (add 1654 (c1532 s h eq) (add 802 (c743 s h eq) (add 844 (c745 s h eq) (add 895 (c777 s h eq) (add 916 (c779 s h eq) (add 940 (c780 s h eq) (add 898 (c778 s h eq) (add 0 (c1529 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1551 : Cut (present s) (2^833) (2^1558 ||| 2^724 ||| 2^688 ||| 2^508) := propagate (add 628 (c1094 s h eq) (add 1582 (c1539 s h eq) (add 592 (c1540 s h eq) (add 593 (c1550 s h eq) (add 1653 (c458 s h eq) (add 676 (c1113 s h eq) (add 490 (c1417 s h eq) (add 0 (c1526 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1552 : Cut (present s) (2^508 ||| 2^593 ||| 2^833) (2^1558) := propagate (add 696 (c973 s h eq) (add 513 (c793 s h eq) (add 507 (c792 s h eq) (add 459 (c791 s h eq) (add 417 (c790 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 628 (c1094 s h eq) (add 1582 (c1539 s h eq) (add 627 (c300 s h eq) (add 1600 (c663 s h eq) (add 1654 (c734 s h eq) (add 1747 (c961 s h eq) (add 405 (c962 s h eq) (add 447 (c963 s h eq) (add 495 (c964 s h eq) (add 531 (c965 s h eq) (add 591 (c966 s h eq) (add 636 (c968 s h eq) (add 639 (c969 s h eq) (add 675 (c970 s h eq) (add 678 (c971 s h eq) (add 687 (c972 s h eq) (add 723 (c974 s h eq) (add 1570 (c1532 s h eq) (add 489 (c1525 s h eq) (add 0 (c977 s h eq) (nil (present s))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1553 : Cut (present s) (2^833 ||| 2^1570) (2^916 ||| 2^892 ||| 2^874 ||| 2^850 ||| 2^801 ||| 2^593) := propagate (add 509 (c1538 s h eq) (add 1033 (c314 s h eq) (add 1024 (c313 s h eq) (add 1021 (c312 s h eq) (add 856 (c292 s h eq) (add 832 (c290 s h eq) (add 808 (c289 s h eq) (add 790 (c288 s h eq) (add 1032 (c287 s h eq) (add 939 (c286 s h eq) (add 855 (c285 s h eq) (add 831 (c284 s h eq) (add 491 (c798 s h eq) (add 895 (c824 s h eq) (add 891 (c846 s h eq) (add 725 (c1037 s h eq) (add 677 (c1527 s h eq) (add 849 (c489 s h eq) (add 826 (c498 s h eq) (add 843 (c1528 s h eq) (add 940 (c311 s h eq) (add 844 (c303 s h eq) (add 0 (c1465 s h eq) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1554 : Cut (present s) (2^508 ||| 2^677 ||| 2^833 ||| 2^1747) (2^1599) := propagate (add 939 (c286 s h eq) (add 831 (c284 s h eq) (add 891 (c978 s h eq) (add 855 (c285 s h eq) (add 1032 (c287 s h eq) (add 801 (c783 s h eq) (add 849 (c489 s h eq) (add 843 (c1528 s h eq) (add 1653 (c1541 s h eq) (add 1661 (c1024 s h eq) (add 1607 (c1020 s h eq) (add 1605 (c980 s h eq) (add 1577 (c502 s h eq) (add 1581 (c493 s h eq) (add 1748 (c322 s h eq) (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1613 (c296 s h eq) (add 1601 (c294 s h eq) (add 1595 (c293 s h eq) (add 1569 (c882 s h eq) (add 1571 (c887 s h eq) (add 1583 (c889 s h eq) (add 1664 (c894 s h eq) (add 1667 (c895 s h eq) (add 1790 (c897 s h eq) (add 1557 (c1000 s h eq) (add 1641 (c1531 s h eq) (add 1643 (c1006 s h eq) (add 1559 (c1027 s h eq) (add 0 (c1533 s h eq) (nil (present s))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1555 : Cut (present s) (2^508 ||| 2^677 ||| 2^833) (2^1600 ||| 2^1558) := propagate (add 939 (c286 s h eq) (add 831 (c284 s h eq) (add 891 (c978 s h eq) (add 855 (c285 s h eq) (add 1032 (c287 s h eq) (add 801 (c783 s h eq) (add 849 (c489 s h eq) (add 843 (c1528 s h eq) (add 1653 (c1541 s h eq) (add 1605 (c980 s h eq) (add 1581 (c493 s h eq) (add 874 (c809 s h eq) (add 892 (c810 s h eq) (add 916 (c811 s h eq) (add 850 (c983 s h eq) (add 593 (c1552 s h eq) (add 1570 (c1553 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 628 (c1094 s h eq) (add 1582 (c1539 s h eq) (add 1599 (c1543 s h eq) (add 1747 (c1554 s h eq) (add 1654 (c1532 s h eq) (add 1569 (c737 s h eq) (add 1641 (c741 s h eq) (add 1557 (c752 s h eq) (add 0 (c1531 s h eq) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1556 : Cut (present s) (2^508 ||| 2^677 ||| 2^833) (2^1558) := propagate (add 696 (c973 s h eq) (add 513 (c793 s h eq) (add 507 (c792 s h eq) (add 459 (c791 s h eq) (add 417 (c790 s h eq) (add 627 (c300 s h eq) (add 849 (c489 s h eq) (add 1581 (c493 s h eq) (add 591 (c511 s h eq) (add 636 (c513 s h eq) (add 675 (c514 s h eq) (add 678 (c515 s h eq) (add 687 (c516 s h eq) (add 723 (c518 s h eq) (add 1605 (c980 s h eq) (add 489 (c984 s h eq) (add 495 (c985 s h eq) (add 531 (c986 s h eq) (add 1653 (c1541 s h eq) (add 1600 (c1555 s h eq) (add 447 (c681 s h eq) (add 639 (c683 s h eq) (add 405 (c1525 s h eq) (add 1557 (c996 s h eq) (add 0 (c1535 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1557 : Cut (present s) (2^508 ||| 2^675) (2^677 ||| 2^593) := propagate (add 509 (c1538 s h eq) (add 725 (c1055 s h eq) (add 491 (c858 s h eq) (add 0 (c1527 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1558 : Cut (present s) (2^508 ||| 2^723) (2^677 ||| 2^593) := propagate (add 509 (c1538 s h eq) (add 725 (c1059 s h eq) (add 491 (c861 s h eq) (add 0 (c1527 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1559 : Cut (present s) (2^405 ||| 2^508 ||| 2^833) (2^1558) := propagate (add 801 (c783 s h eq) (add 874 (c809 s h eq) (add 892 (c810 s h eq) (add 916 (c811 s h eq) (add 850 (c983 s h eq) (add 593 (c1552 s h eq) (add 1570 (c1553 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 628 (c1094 s h eq) (add 1582 (c1539 s h eq) (add 1654 (c747 s h eq) (add 1581 (c988 s h eq) (add 1605 (c989 s h eq) (add 1653 (c990 s h eq) (add 1747 (c994 s h eq) (add 1557 (c1535 s h eq) (add 1600 (c1532 s h eq) (add 0 (c996 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1560 : Cut (present s) (2^489) (2^677 ||| 2^593) := propagate (add 509 (c1538 s h eq) (add 491 (c804 s h eq) (add 725 (c1047 s h eq) (add 0 (c1527 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1561 : Cut (present s) (2^678) (2^677 ||| 2^593) := propagate (add 509 (c1538 s h eq) (add 491 (c859 s h eq) (add 725 (c1056 s h eq) (add 0 (c1527 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1562 : Cut (present s) (2^508 ||| 2^687) (2^677 ||| 2^593) := propagate (add 509 (c1538 s h eq) (add 491 (c869 s h eq) (add 725 (c1057 s h eq) (add 0 (c1527 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1563 : Cut (present s) (2^491 ||| 2^833 ||| 2^1557 ||| 2^1747) (2^1664) := propagate (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1613 (c296 s h eq) (add 1571 (c887 s h eq) (add 1577 (c888 s h eq) (add 0 (c1446 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1564 : Cut (present s) (2^491 ||| 2^508 ||| 2^833 ||| 2^1654) (2^895) := propagate (add 850 (c983 s h eq) (add 916 (c811 s h eq) (add 892 (c810 s h eq) (add 874 (c809 s h eq) (add 1033 (c314 s h eq) (add 1024 (c313 s h eq) (add 1021 (c312 s h eq) (add 856 (c292 s h eq) (add 832 (c290 s h eq) (add 808 (c289 s h eq) (add 790 (c288 s h eq) (add 802 (c743 s h eq) (add 826 (c744 s h eq) (add 844 (c745 s h eq) (add 940 (c780 s h eq) (add 898 (c830 s h eq) (add 0 (c1529 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1565 : Cut (present s) (2^508 ||| 2^639 ||| 2^833) (2^1558) := propagate (add 509 (c1538 s h eq) (add 677 (c1556 s h eq) (add 801 (c783 s h eq) (add 874 (c809 s h eq) (add 892 (c810 s h eq) (add 916 (c811 s h eq) (add 850 (c983 s h eq) (add 593 (c1552 s h eq) (add 1570 (c1553 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 628 (c1094 s h eq) (add 1582 (c1539 s h eq) (add 1748 (c322 s h eq) (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1613 (c296 s h eq) (add 1601 (c294 s h eq) (add 1595 (c293 s h eq) (add 895 (c390 s h eq) (add 1664 (c420 s h eq) (add 725 (c1054 s h eq) (add 1599 (c332 s h eq) (add 1600 (c683 s h eq) (add 1607 (c1023 s h eq) (add 1667 (c1025 s h eq) (add 1790 (c1026 s h eq) (add 491 (c1527 s h eq) (add 1569 (c797 s h eq) (add 1583 (c800 s h eq) (add 1643 (c815 s h eq) (add 1661 (c816 s h eq) (add 1654 (c1564 s h eq) (add 1747 (c1532 s h eq) (add 1571 (c887 s h eq) (add 1577 (c888 s h eq) (add 826 (c1157 s h eq) (add 1557 (c1563 s h eq) (add 1559 (c1533 s h eq) (add 1641 (c1027 s h eq) (add 1581 (c883 s h eq) (add 1605 (c884 s h eq) (add 849 (c1546 s h eq) (add 1653 (c1531 s h eq) (add 0 (c345 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1566 : Cut (present s) (2^508 ||| 2^531) (2^677 ||| 2^593) := propagate (add 509 (c1538 s h eq) (add 725 (c1050 s h eq) (add 491 (c807 s h eq) (add 0 (c1527 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1567 : Cut (present s) (2^447 ||| 2^508 ||| 2^833) (2^1558) := propagate (add 509 (c1538 s h eq) (add 677 (c1556 s h eq) (add 801 (c783 s h eq) (add 874 (c809 s h eq) (add 892 (c810 s h eq) (add 916 (c811 s h eq) (add 850 (c983 s h eq) (add 593 (c1552 s h eq) (add 1570 (c1553 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 628 (c1094 s h eq) (add 1582 (c1539 s h eq) (add 1748 (c322 s h eq) (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1613 (c296 s h eq) (add 1601 (c294 s h eq) (add 1595 (c293 s h eq) (add 895 (c388 s h eq) (add 1664 (c418 s h eq) (add 849 (c519 s h eq) (add 1581 (c521 s h eq) (add 725 (c1045 s h eq) (add 1605 (c999 s h eq) (add 1607 (c1002 s h eq) (add 1790 (c1012 s h eq) (add 1667 (c1177 s h eq) (add 1600 (c681 s h eq) (add 491 (c1527 s h eq) (add 1583 (c800 s h eq) (add 1643 (c815 s h eq) (add 1661 (c816 s h eq) (add 1654 (c1564 s h eq) (add 1747 (c1532 s h eq) (add 1571 (c887 s h eq) (add 1577 (c888 s h eq) (add 826 (c1157 s h eq) (add 1559 (c1533 s h eq) (add 1641 (c1546 s h eq) (add 0 (c1027 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1568 : Cut (present s) (2^508 ||| 2^636 ||| 2^833) (2^1558) := propagate (add 509 (c1538 s h eq) (add 677 (c1556 s h eq) (add 801 (c783 s h eq) (add 874 (c809 s h eq) (add 892 (c810 s h eq) (add 916 (c811 s h eq) (add 850 (c983 s h eq) (add 593 (c1552 s h eq) (add 1570 (c1553 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 628 (c1094 s h eq) (add 1582 (c1539 s h eq) (add 1748 (c322 s h eq) (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1613 (c296 s h eq) (add 1601 (c294 s h eq) (add 1595 (c293 s h eq) (add 895 (c389 s h eq) (add 1664 (c419 s h eq) (add 725 (c1053 s h eq) (add 1599 (c331 s h eq) (add 1600 (c682 s h eq) (add 491 (c1527 s h eq) (add 1569 (c797 s h eq) (add 1583 (c800 s h eq) (add 1607 (c814 s h eq) (add 1643 (c815 s h eq) (add 1661 (c816 s h eq) (add 1654 (c1564 s h eq) (add 1747 (c1532 s h eq) (add 1581 (c883 s h eq) (add 1571 (c887 s h eq) (add 1577 (c888 s h eq) (add 1667 (c895 s h eq) (add 1790 (c897 s h eq) (add 826 (c1157 s h eq) (add 1605 (c884 s h eq) (add 1557 (c1563 s h eq) (add 1559 (c1533 s h eq) (add 1641 (c1027 s h eq) (add 849 (c1546 s h eq) (add 1653 (c1531 s h eq) (add 0 (c345 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1569 : Cut (present s) (2^495 ||| 2^508) (2^677 ||| 2^593) := propagate (add 509 (c1538 s h eq) (add 491 (c805 s h eq) (add 725 (c1048 s h eq) (add 0 (c1527 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1570 : Cut (present s) (2^508 ||| 2^833) (2^1558) := propagate (add 509 (c1538 s h eq) (add 628 (c1094 s h eq) (add 1582 (c1539 s h eq) (add 627 (c300 s h eq) (add 801 (c783 s h eq) (add 1606 (c787 s h eq) (add 1642 (c788 s h eq) (add 417 (c790 s h eq) (add 459 (c791 s h eq) (add 507 (c792 s h eq) (add 513 (c793 s h eq) (add 874 (c809 s h eq) (add 892 (c810 s h eq) (add 916 (c811 s h eq) (add 696 (c973 s h eq) (add 850 (c983 s h eq) (add 593 (c1552 s h eq) (add 1570 (c1553 s h eq) (add 677 (c1556 s h eq) (add 675 (c1557 s h eq) (add 723 (c1558 s h eq) (add 405 (c1559 s h eq) (add 489 (c1560 s h eq) (add 678 (c1561 s h eq) (add 687 (c1562 s h eq) (add 639 (c1565 s h eq) (add 531 (c1566 s h eq) (add 447 (c1567 s h eq) (add 636 (c1568 s h eq) (add 495 (c1569 s h eq) (add 591 (c1525 s h eq) (add 1599 (c330 s h eq) (add 1600 (c679 s h eq) (add 1641 (c733 s h eq) (add 1654 (c750 s h eq) (add 725 (c1051 s h eq) (add 1747 (c1532 s h eq) (add 491 (c1527 s h eq) (add 1569 (c882 s h eq) (add 1581 (c883 s h eq) (add 1577 (c888 s h eq) (add 1664 (c894 s h eq) (add 826 (c1157 s h eq) (add 1605 (c884 s h eq) (add 1557 (c1563 s h eq) (add 849 (c1546 s h eq) (add 1653 (c1531 s h eq) (add 0 (c345 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1571 : Cut (present s) (2^459 ||| 2^688 ||| 2^833) (2^1558) := propagate (add 1654 (c1275 s h eq) (add 1642 (c1274 s h eq) (add 1606 (c1273 s h eq) (add 849 (c1270 s h eq) (add 1570 (c1262 s h eq) (add 801 (c1259 s h eq) (add 628 (c1094 s h eq) (add 1582 (c1539 s h eq) (add 1032 (c287 s h eq) (add 939 (c286 s h eq) (add 855 (c285 s h eq) (add 831 (c284 s h eq) (add 891 (c426 s h eq) (add 1747 (c1162 s h eq) (add 843 (c1528 s h eq) (add 1600 (c1532 s h eq) (add 0 (c707 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1572 : Cut (present s) (2^688 ||| 2^696) 0 := propagate (add 509 (c1538 s h eq) (add 677 (c1258 s h eq) (add 593 (c1256 s h eq) (add 491 (c860 s h eq) (add 725 (c1058 s h eq) (add 0 (c1527 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1573 : Cut (present s) (2^417 ||| 2^688 ||| 2^833) 0 := propagate (add 509 (c1538 s h eq) (add 1643 (c1297 s h eq) (add 874 (c1279 s h eq) (add 850 (c1277 s h eq) (add 844 (c1276 s h eq) (add 849 (c1270 s h eq) (add 1571 (c1267 s h eq) (add 826 (c1266 s h eq) (add 802 (c1264 s h eq) (add 801 (c1259 s h eq) (add 677 (c1258 s h eq) (add 593 (c1256 s h eq) (add 1748 (c322 s h eq) (add 1033 (c314 s h eq) (add 1024 (c313 s h eq) (add 1021 (c312 s h eq) (add 1655 (c299 s h eq) (add 1649 (c298 s h eq) (add 1613 (c296 s h eq) (add 1601 (c294 s h eq) (add 1595 (c293 s h eq) (add 856 (c292 s h eq) (add 832 (c290 s h eq) (add 808 (c289 s h eq) (add 790 (c288 s h eq) (add 1032 (c287 s h eq) (add 939 (c286 s h eq) (add 855 (c285 s h eq) (add 831 (c284 s h eq) (add 891 (c361 s h eq) (add 895 (c387 s h eq) (add 1664 (c417 s h eq) (add 491 (c803 s h eq) (add 1790 (c1303 s h eq) (add 843 (c1528 s h eq) (add 725 (c1527 s h eq) (add 940 (c311 s h eq) (add 1559 (c1040 s h eq) (add 1577 (c1041 s h eq) (add 1583 (c1042 s h eq) (add 1607 (c1044 s h eq) (add 892 (c1061 s h eq) (add 1661 (c1299 s h eq) (add 916 (c1301 s h eq) (add 1667 (c1533 s h eq) (add 898 (c1529 s h eq) (add 0 (c831 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1574 : Cut (present s) (2^688 ||| 2^723) 0 := propagate (add 509 (c1538 s h eq) (add 677 (c1258 s h eq) (add 593 (c1256 s h eq) (add 725 (c1059 s h eq) (add 491 (c1289 s h eq) (add 0 (c1527 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1575 : Cut (present s) (2^513 ||| 2^688) 0 := propagate (add 509 (c1538 s h eq) (add 677 (c1258 s h eq) (add 593 (c1256 s h eq) (add 491 (c806 s h eq) (add 725 (c1049 s h eq) (add 0 (c1527 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1576 : Cut (present s) (2^688 ||| 2^833) (2^1558) := propagate (add 509 (c1538 s h eq) (add 627 (c300 s h eq) (add 593 (c1256 s h eq) (add 677 (c1258 s h eq) (add 405 (c1268 s h eq) (add 447 (c1269 s h eq) (add 495 (c1280 s h eq) (add 507 (c1281 s h eq) (add 591 (c1283 s h eq) (add 636 (c1285 s h eq) (add 639 (c1286 s h eq) (add 675 (c1287 s h eq) (add 687 (c1288 s h eq) (add 489 (c1560 s h eq) (add 678 (c1561 s h eq) (add 459 (c1571 s h eq) (add 696 (c1572 s h eq) (add 417 (c1573 s h eq) (add 723 (c1574 s h eq) (add 513 (c1575 s h eq) (add 531 (c1525 s h eq) (add 725 (c1050 s h eq) (add 491 (c1282 s h eq) (add 0 (c1527 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1577 : Cut (present s) (2^724) 0 := propagate (add 1606 (c1310 s h eq) (add 0 (c1484 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1578 : Cut (present s) (2^833) (2^1558) := propagate (add 724 (c1577 s h eq) (add 508 (c1570 s h eq) (add 688 (c1576 s h eq) (add 0 (c1551 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1579 : Cut (present s) (2^531) (2^688 ||| 2^508) := propagate (add 724 (c1577 s h eq) (add 509 (c1538 s h eq) (add 593 (c965 s h eq) (add 725 (c1050 s h eq) (add 592 (c1080 s h eq) (add 628 (c1104 s h eq) (add 490 (c1420 s h eq) (add 677 (c1472 s h eq) (add 676 (c1526 s h eq) (add 491 (c1527 s h eq) (add 0 (c1130 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1580 : Cut (present s) (2^459 ||| 2^491) (2^845 ||| 2^833) := propagate (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 851 (c794 s h eq) (add 803 (c589 s h eq) (add 941 (c592 s h eq) (add 1034 (c593 s h eq) (add 0 (c1530 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1581 : Cut (present s) (2^491 ||| 2^507) (2^845 ||| 2^833 ||| 2^688 ||| 2^592 ||| 2^508) := propagate (add 724 (c1577 s h eq) (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 851 (c794 s h eq) (add 490 (c252 s h eq) (add 803 (c486 s h eq) (add 676 (c1129 s h eq) (add 628 (c1526 s h eq) (add 941 (c1099 s h eq) (add 1034 (c1100 s h eq) (add 0 (c1530 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1582 : Cut (present s) (2^675) (2^688 ||| 2^592 ||| 2^508 ||| 2^490) := propagate (add 724 (c1577 s h eq) (add 628 (c1109 s h eq) (add 676 (c1134 s h eq) (add 0 (c1526 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1583 : Cut (present s) (2^723) (2^688 ||| 2^592 ||| 2^508 ||| 2^490) := propagate (add 724 (c1577 s h eq) (add 628 (c1111 s h eq) (add 676 (c1136 s h eq) (add 0 (c1526 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1584 : Cut (present s) (2^687) (2^688 ||| 2^592 ||| 2^508 ||| 2^490) := propagate (add 724 (c1577 s h eq) (add 628 (c1110 s h eq) (add 676 (c1135 s h eq) (add 0 (c1526 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1585 : Cut (present s) (2^491) (2^1558 ||| 2^688 ||| 2^678 ||| 2^639 ||| 2^636 ||| 2^591 ||| 2^508 ||| 2^495 ||| 2^489 ||| 2^447) := propagate (add 509 (c1538 s h eq) (add 724 (c1577 s h eq) (add 845 (c1475 s h eq) (add 531 (c1579 s h eq) (add 833 (c1578 s h eq) (add 490 (c252 s h eq) (add 1582 (c799 s h eq) (add 405 (c802 s h eq) (add 417 (c803 s h eq) (add 513 (c806 s h eq) (add 696 (c860 s h eq) (add 592 (c1540 s h eq) (add 459 (c1580 s h eq) (add 507 (c1581 s h eq) (add 675 (c1582 s h eq) (add 723 (c1583 s h eq) (add 687 (c1584 s h eq) (add 627 (c1525 s h eq) (add 628 (c1106 s h eq) (add 676 (c1132 s h eq) (add 0 (c1526 s h eq) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1586 : Cut (present s) (2^725) (2^688 ||| 2^508) := propagate (add 724 (c1577 s h eq) (add 490 (c253 s h eq) (add 0 (c1444 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1587 : Cut (present s) (2^593) (2^688 ||| 2^508) := propagate (add 724 (c1577 s h eq) (add 1653 (c458 s h eq) (add 592 (c1062 s h eq) (add 628 (c1089 s h eq) (add 676 (c1113 s h eq) (add 490 (c1417 s h eq) (add 0 (c1526 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1588 : Cut (present s) 0 (2^1558 ||| 2^688 ||| 2^677 ||| 2^639 ||| 2^636 ||| 2^591 ||| 2^508 ||| 2^495 ||| 2^447) := propagate (add 509 (c1538 s h eq) (add 593 (c1587 s h eq) (add 725 (c1586 s h eq) (add 489 (c1560 s h eq) (add 678 (c1561 s h eq) (add 491 (c1527 s h eq) (add 0 (c1585 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1589 : Cut (present s) 0 (2^1558 ||| 2^688 ||| 2^639 ||| 2^636 ||| 2^591 ||| 2^508 ||| 2^495 ||| 2^447) := propagate (add 509 (c1538 s h eq) (add 724 (c1577 s h eq) (add 593 (c1587 s h eq) (add 531 (c1579 s h eq) (add 833 (c1578 s h eq) (add 845 (c1475 s h eq) (add 677 (c1588 s h eq) (add 851 (c491 s h eq) (add 857 (c492 s h eq) (add 627 (c512 s h eq) (add 687 (c516 s h eq) (add 490 (c1472 s h eq) (add 459 (c1419 s h eq) (add 803 (c589 s h eq) (add 893 (c591 s h eq) (add 941 (c592 s h eq) (add 1034 (c593 s h eq) (add 0 (c1530 s h eq) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1590 : Cut (present s) (2^459) (2^857 ||| 2^851 ||| 2^845 ||| 2^833) := propagate (add 803 (c589 s h eq) (add 893 (c591 s h eq) (add 941 (c592 s h eq) (add 1034 (c593 s h eq) (add 0 (c1530 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1591 : Cut (present s) (2^447 ||| 2^843 ||| 2^893 ||| 2^1557) (2^1747 ||| 2^1642 ||| 2^1606 ||| 2^1570 ||| 2^1558 ||| 2^892 ||| 2^874 ||| 2^856 ||| 2^850 ||| 2^826 ||| 2^808) := propagate (add 940 (c556 s h eq) (add 916 (c555 s h eq) (add 898 (c554 s h eq) (add 1582 (c998 s h eq) (add 802 (c549 s h eq) (add 1654 (c752 s h eq) (add 844 (c551 s h eq) (add 1033 (c557 s h eq) (add 1600 (c1434 s h eq) (add 0 (c1532 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1592 : Cut (present s) (2^447 ||| 2^831 ||| 2^893 ||| 2^1557) (2^1649 ||| 2^1643 ||| 2^1613 ||| 2^1595 ||| 2^1577) := propagate (add 1583 (c317 s h eq) (add 1661 (c564 s h eq) (add 1607 (c559 s h eq) (add 1655 (c563 s h eq) (add 1571 (c558 s h eq) (add 1664 (c418 s h eq) (add 1748 (c386 s h eq) (add 1601 (c1015 s h eq) (add 1790 (c1016 s h eq) (add 1667 (c1236 s h eq) (add 1559 (c1235 s h eq) (add 0 (c1533 s h eq) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1593 : Cut (present s) (2^447 ||| 2^801 ||| 2^893) (2^1747 ||| 2^1642 ||| 2^1606 ||| 2^1570 ||| 2^1558 ||| 2^892 ||| 2^874 ||| 2^856 ||| 2^850 ||| 2^826 ||| 2^808) := propagate (add 940 (c556 s h eq) (add 916 (c555 s h eq) (add 898 (c554 s h eq) (add 1582 (c998 s h eq) (add 802 (c531 s h eq) (add 1654 (c735 s h eq) (add 844 (c706 s h eq) (add 1600 (c1532 s h eq) (add 1033 (c688 s h eq) (add 0 (c1434 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1594 : Cut (present s) (2^939) (2^1605 ||| 2^1599 ||| 2^1569) := propagate (add 1557 (c677 s h eq) (add 1653 (c958 s h eq) (add 0 (c1402 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1595 : Cut (present s) (2^447 ||| 2^831 ||| 2^893) (2^1649 ||| 2^1643 ||| 2^1641 ||| 2^1613 ||| 2^1605 ||| 2^1599 ||| 2^1595 ||| 2^1577 ||| 2^1569) := propagate (add 1581 (c521 s h eq) (add 1653 (c368 s h eq) (add 1557 (c1592 s h eq) (add 0 (c1531 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1596 : Cut (present s) (2^447 ||| 2^893) 7932360166132991037324662611324863024306554690782077612390992419467220765371050037679139643389689232392242486240898152995774196967677197212727942600972321354619121591725572299531685782929716719118266074798037080561157624338647883866961738202443956240887075537045849354347711787867267802194935222488172284841624320608557890881955172157467729478842994881341049662179346416131424724477078966321355949627873553500582440402553826286787363773646542559768434813210637956810632116997557753050233244826353844319712006284000040188903424 := propagate (add 939 (c1594 s h eq) (add 1581 (c521 s h eq) (add 849 (c519 s h eq) (add 891 (c577 s h eq) (add 801 (c1593 s h eq) (add 831 (c1595 s h eq) (add 843 (c1528 s h eq) (add 1653 (c301 s h eq) (add 1557 (c1591 s h eq) (add 0 (c1531 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1597 : Cut (present s) (2^447) 7932360166132991037324662611299344039582254099477906199383722229511442669072748468404439462560196077146748711701603604332560874139784973838389104839225937753193159925384887932889819477723487766399387336923402318075716458943402600317238846841649399234762916572934615974287762480541970448080900714250124821089293482330900850748193720545595552930398781318657803678413434666765591679444188573167948138394486017235318273176511270437079386692797264438028624651956404210773716094756344277882866705459283869929497531503882191851487232 := propagate (add 1582 (c998 s h eq) (add 851 (c520 s h eq) (add 849 (c519 s h eq) (add 833 (c1578 s h eq) (add 831 (c1357 s h eq) (add 1034 (c1530 s h eq) (add 801 (c522 s h eq) (add 802 (c574 s h eq) (add 1654 (c934 s h eq) (add 898 (c939 s h eq) (add 916 (c940 s h eq) (add 1033 (c953 s h eq) (add 1600 (c1532 s h eq) (add 940 (c680 s h eq) (add 844 (c1434 s h eq) (add 843 (c652 s h eq) (add 891 (c654 s h eq) (add 0 (c1528 s h eq) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1598 : Cut (present s) (2^447 ||| 2^803) 7932360166132991037324662611324863024306554690782077612390992419467220765371050037679139643389689232392242486240898152995774196967677197212727942600972321354619121591725572299531685782929716719118266074798037080561111603394395408579723867989559757207706455293366392154146946165750537701074943064939743749002483349528254131840030893039161907156154066281795654123985359425189662421272246583763303226891458589648815967423577908362536249046749072542752238849366886805527276313128941433659498998877079590312111671067345542761676800 := propagate (add 1582 (c998 s h eq) (add 1581 (c521 s h eq) (add 1664 (c418 s h eq) (add 1661 (c646 s h eq) (add 1654 (c736 s h eq) (add 1571 (c1148 s h eq) (add 1667 (c1150 s h eq) (add 1600 (c1532 s h eq) (add 1653 (c666 s h eq) (add 1601 (c673 s h eq) (add 1607 (c674 s h eq) (add 1748 (c691 s h eq) (add 1790 (c694 s h eq) (add 1557 (c1531 s h eq) (add 1583 (c317 s h eq) (add 1655 (c676 s h eq) (add 1559 (c670 s h eq) (add 0 (c1533 s h eq) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1599 : Cut (present s) (2^447 ||| 2^677) (2^1558 ||| 2^688 ||| 2^508) := propagate (add 724 (c1577 s h eq) (add 1581 (c521 s h eq) (add 851 (c520 s h eq) (add 849 (c519 s h eq) (add 857 (c492 s h eq) (add 808 (c497 s h eq) (add 826 (c498 s h eq) (add 1577 (c502 s h eq) (add 1595 (c503 s h eq) (add 1613 (c505 s h eq) (add 1606 (c982 s h eq) (add 490 (c1472 s h eq) (add 1569 (c254 s h eq) (add 1570 (c255 s h eq) (add 1642 (c258 s h eq) (add 1747 (c259 s h eq) (add 892 (c305 s h eq) (add 850 (c499 s h eq) (add 1649 (c507 s h eq) (add 1032 (c1427 s h eq) (add 845 (c1442 s h eq) (add 1605 (c1394 s h eq) (add 1599 (c1395 s h eq) (add 855 (c490 s h eq) (add 1643 (c506 s h eq) (add 1641 (c495 s h eq) (add 856 (c500 s h eq) (add 874 (c501 s h eq) (add 939 (c1594 s h eq) (add 893 (c1596 s h eq) (add 803 (c1598 s h eq) (add 831 (c1357 s h eq) (add 941 (c1597 s h eq) (add 801 (c446 s h eq) (add 891 (c451 s h eq) (add 843 (c1528 s h eq) (add 1653 (c301 s h eq) (add 1557 (c696 s h eq) (add 0 (c1531 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1600 : Cut (present s) (2^941) (2^1641 ||| 2^1605 ||| 2^1599 ||| 2^1581 ||| 2^1569 ||| 2^1032 ||| 2^939 ||| 2^855 ||| 2^849) := propagate (add 801 (c446 s h eq) (add 831 (c447 s h eq) (add 891 (c451 s h eq) (add 843 (c1528 s h eq) (add 1653 (c301 s h eq) (add 1557 (c696 s h eq) (add 0 (c1531 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1601 : Cut (present s) (2^491 ||| 2^1557 ||| 2^1747) (2^1664 ||| 2^1649 ||| 2^1613 ||| 2^1577 ||| 2^1571) := propagate (add 1655 (c1446 s h eq) (add 0 (c1160 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1602 : Cut (present s) (2^447 ||| 2^491 ||| 2^803 ||| 2^1557) (2^1642 ||| 2^1641 ||| 2^1613 ||| 2^1606 ||| 2^1605 ||| 2^1599 ||| 2^1577 ||| 2^1558) := propagate (add 1649 (c943 s h eq) (add 1643 (c815 s h eq) (add 1595 (c801 s h eq) (add 1570 (c798 s h eq) (add 1569 (c797 s h eq) (add 1664 (c418 s h eq) (add 1571 (c1148 s h eq) (add 1747 (c1598 s h eq) (add 0 (c1601 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c1603 : Cut (present s) (2^447 ||| 2^491 ||| 2^1557) (2^1642 ||| 2^1641 ||| 2^1613 ||| 2^1606 ||| 2^1605 ||| 2^1599 ||| 2^1577 ||| 2^1558 ||| 2^1032 ||| 2^939 ||| 2^855 ||| 2^845) := propagate (add 849 (c519 s h eq) (add 1581 (c521 s h eq) (add 1569 (c797 s h eq) (add 941 (c1600 s h eq) (add 1649 (c943 s h eq) (add 1570 (c798 s h eq) (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 1582 (c998 s h eq) (add 851 (c520 s h eq) (add 1664 (c418 s h eq) (add 833 (c1578 s h eq) (add 803 (c1602 s h eq) (add 831 (c1357 s h eq) (add 1034 (c1530 s h eq) (add 801 (c522 s h eq) (add 1654 (c934 s h eq) (add 843 (c947 s h eq) (add 1600 (c1154 s h eq) (add 891 (c1528 s h eq) (add 1747 (c1532 s h eq) (add 1571 (c353 s h eq) (add 0 (c1601 s h eq) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1604 : Cut (present s) (2^1653) (2^1032 ||| 2^939 ||| 2^855 ||| 2^849) := propagate (add 843 (c301 s h eq) (add 891 (c350 s h eq) (add 831 (c368 s h eq) (add 801 (c528 s h eq) (add 0 (c1528 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1605 : Cut (present s) (2^447 ||| 2^831 ||| 2^1557) 104951860032405990256549469766582865633794189831713524943979656450479881292600658305160181983729893037893005693495663235160888652877212825629313168329468240954376466322300327063274719830732678875853169398056115599389331023358117969976218742877698924632558754934349340890731188093338619394408223079141683627059699533893632908200687724891652680925583505496111316552444056340088454212967668702160988822742477901551208688491628478000965759729995854602096472347575099589399228678354889635700074238787452928 := propagate (add 1582 (c998 s h eq) (add 1664 (c418 s h eq) (add 1748 (c386 s h eq) (add 1600 (c685 s h eq) (add 1601 (c1015 s h eq) (add 1790 (c1016 s h eq) (add 1667 (c1236 s h eq) (add 1559 (c1235 s h eq) (add 1747 (c1532 s h eq) (add 1571 (c1533 s h eq) (add 0 (c887 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1606 : Cut (present s) (2^447 ||| 2^491 ||| 2^845 ||| 2^1557) 801159236888959581575019812684995473474840130087754201938619023476670760586395410489929447490721323721796483256683014565051058510347090728902489267990294868083536491583280685453938339740937873060385930261451215167012115329352957935145606467870580970102768536901123137675795921363935751699962221105042402860847280425838034242505864644630483524668446662556672424681632869141883286283281726601377674405376862372393826337540579342406467708614570599087160392813934059642387999664311810570987680733069312 := propagate (add 1570 (c798 s h eq) (add 1583 (c800 s h eq) (add 1595 (c801 s h eq) (add 1607 (c814 s h eq) (add 1643 (c815 s h eq) (add 1661 (c816 s h eq) (add 1649 (c943 s h eq) (add 1655 (c684 s h eq) (add 831 (c1605 s h eq) (add 802 (c1401 s h eq) (add 844 (c1447 s h eq) (add 850 (c374 s h eq) (add 1582 (c998 s h eq) (add 849 (c519 s h eq) (add 1664 (c418 s h eq) (add 892 (c1448 s h eq) (add 891 (c1528 s h eq) (add 1571 (c353 s h eq) (add 898 (c436 s h eq) (add 916 (c437 s h eq) (add 940 (c438 s h eq) (add 1033 (c439 s h eq) (add 1747 (c1601 s h eq) (add 1600 (c1434 s h eq) (add 0 (c1532 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1607 : Cut (present s) (2^491 ||| 2^801 ||| 2^1557) (2^1664 ||| 2^1655 ||| 2^1654 ||| 2^1642 ||| 2^1613 ||| 2^1606 ||| 2^1582 ||| 2^1577 ||| 2^1558) := propagate (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1583 (c800 s h eq) (add 1570 (c798 s h eq) (add 1571 (c533 s h eq) (add 1667 (c1149 s h eq) (add 1747 (c1601 s h eq) (add 1600 (c1532 s h eq) (add 1601 (c673 s h eq) (add 1748 (c691 s h eq) (add 1790 (c694 s h eq) (add 1559 (c670 s h eq) (add 0 (c1533 s h eq) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1608 : Cut (present s) (2^447 ||| 2^491) 293321663862031437486035907776536925340074016892235004312764895330714587178297422077796428008760650721773241832203587447251423093051289647916373504163284688198908680658849728256211733865381840485197734586346342547965525370934891057241681907959038521100828139339895683282992848112258274902859354598512214616587306938370798680852121141664423425553063843643072198829037176878279240168526249503720235541859483076407803804444883562576575996306131366554770260993725394462262072346405214182919781744640 := propagate (add 849 (c519 s h eq) (add 1653 (c1604 s h eq) (add 1649 (c943 s h eq) (add 1570 (c798 s h eq) (add 1569 (c797 s h eq) (add 1582 (c998 s h eq) (add 1581 (c521 s h eq) (add 1664 (c418 s h eq) (add 1557 (c1531 s h eq) (add 845 (c1603 s h eq) (add 1654 (c1436 s h eq) (add 1655 (c684 s h eq) (add 801 (c1607 s h eq) (add 843 (c1606 s h eq) (add 1600 (c1019 s h eq) (add 1747 (c1532 s h eq) (add 1571 (c887 s h eq) (add 0 (c1601 s h eq) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1609 : Cut (present s) (2^1599) (2^1642 ||| 2^1606 ||| 2^1582 ||| 2^1570 ||| 2^1558) := propagate (add 1600 (c664 s h eq) (add 0 (c1543 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1610 : Cut (present s) (2^447) (2^1558 ||| 2^688 ||| 2^508) := propagate (add 509 (c1538 s h eq) (add 724 (c1577 s h eq) (add 593 (c1587 s h eq) (add 725 (c1586 s h eq) (add 1581 (c521 s h eq) (add 1582 (c998 s h eq) (add 592 (c1067 s h eq) (add 628 (c1101 s h eq) (add 677 (c1599 s h eq) (add 491 (c1527 s h eq) (add 490 (c252 s h eq) (add 1569 (c797 s h eq) (add 1570 (c798 s h eq) (add 676 (c1526 s h eq) (add 808 (c1118 s h eq) (add 826 (c1119 s h eq) (add 1606 (c1124 s h eq) (add 1577 (c1126 s h eq) (add 1613 (c1127 s h eq) (add 1642 (c1125 s h eq) (add 1641 (c1123 s h eq) (add 874 (c1153 s h eq) (add 1605 (c1451 s h eq) (add 855 (c1121 s h eq) (add 856 (c1155 s h eq) (add 1599 (c1609 s h eq) (add 939 (c1594 s h eq) (add 1032 (c1608 s h eq) (add 1653 (c930 s h eq) (add 0 (c1477 s h eq) (nil (present s)))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1611 : Cut (present s) (2^636) (2^688 ||| 2^508) := propagate (add 509 (c1538 s h eq) (add 724 (c1577 s h eq) (add 593 (c1587 s h eq) (add 725 (c1586 s h eq) (add 677 (c513 s h eq) (add 592 (c1083 s h eq) (add 628 (c1107 s h eq) (add 676 (c1133 s h eq) (add 491 (c1527 s h eq) (add 490 (c1526 s h eq) (add 0 (c252 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1612 : Cut (present s) (2^495) (2^688 ||| 2^508) := propagate (add 724 (c1577 s h eq) (add 509 (c1538 s h eq) (add 593 (c1587 s h eq) (add 725 (c1586 s h eq) (add 490 (c1443 s h eq) (add 491 (c252 s h eq) (add 677 (c508 s h eq) (add 0 (c1527 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1613 : Cut (present s) (2^591) (2^688 ||| 2^508) := propagate (add 509 (c1538 s h eq) (add 724 (c1577 s h eq) (add 593 (c1587 s h eq) (add 725 (c1586 s h eq) (add 677 (c511 s h eq) (add 592 (c1081 s h eq) (add 628 (c1105 s h eq) (add 676 (c1131 s h eq) (add 491 (c1527 s h eq) (add 490 (c1526 s h eq) (add 0 (c252 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1614 : Cut (present s) (2^491 ||| 2^1654) (2^941 ||| 2^845 ||| 2^833) := propagate (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 851 (c794 s h eq) (add 803 (c736 s h eq) (add 1034 (c934 s h eq) (add 0 (c1530 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1615 : Cut (present s) (2^491 ||| 2^1557 ||| 2^1747) (2^1664 ||| 2^1613 ||| 2^1577) := propagate (add 1649 (c943 s h eq) (add 1571 (c887 s h eq) (add 0 (c1601 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1616 : Cut (present s) (2^491 ||| 2^1557 ||| 2^1667) 138265073235097872253230185519089360251303502497235159231386189802741406315643208078697613721270028054027378482103676815975299627341546063929392611827755157491752963884434490536904942575343126000669385299796595567148766771607160438080320905133880442338618037210209186467597023668274896650315516936574047809961984 := propagate (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 851 (c794 s h eq) (add 803 (c1150 s h eq) (add 802 (c1151 s h eq) (add 850 (c1152 s h eq) (add 1034 (c1530 s h eq) (add 843 (c947 s h eq) (add 891 (c1528 s h eq) (add 892 (c434 s h eq) (add 844 (c654 s h eq) (add 0 (c1529 s h eq) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1617 : Cut (present s) (2^491 ||| 2^639) 293321663862009206532213348591602813119966082345956788580277700648904147854071005138569147667923020049529549776468821087269914006773319665561472677522922947162182344210833461899524007588098064842950592024507239001132449056772516654667707718843127191957861100476099905824435410205040391075277114884961301783488069184616525512735944522828459178734704900116215502140199571314898302547165521445206246595275065764163262284000781446135798406087599083149241729679872797201178825617016535879618803007488 := propagate (add 1569 (c797 s h eq) (add 1570 (c798 s h eq) (add 1599 (c1609 s h eq) (add 939 (c1594 s h eq) (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1583 (c800 s h eq) (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 851 (c794 s h eq) (add 1024 (c649 s h eq) (add 1664 (c420 s h eq) (add 895 (c390 s h eq) (add 833 (c1578 s h eq) (add 941 (c1600 s h eq) (add 1653 (c1604 s h eq) (add 1557 (c1531 s h eq) (add 1654 (c1614 s h eq) (add 1747 (c1615 s h eq) (add 1600 (c1532 s h eq) (add 832 (c669 s h eq) (add 1601 (c673 s h eq) (add 940 (c680 s h eq) (add 1033 (c688 s h eq) (add 1748 (c691 s h eq) (add 1790 (c694 s h eq) (add 916 (c698 s h eq) (add 831 (c687 s h eq) (add 1655 (c676 s h eq) (add 1559 (c670 s h eq) (add 898 (c708 s h eq) (add 1021 (c709 s h eq) (add 801 (c1607 s h eq) (add 1667 (c1616 s h eq) (add 1571 (c1533 s h eq) (add 891 (c353 s h eq) (add 803 (c1148 s h eq) (add 843 (c1528 s h eq) (add 1034 (c1530 s h eq) (add 0 (c947 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1618 : Cut (present s) (2^491) (2^1558 ||| 2^688 ||| 2^508) := propagate (add 509 (c1538 s h eq) (add 724 (c1577 s h eq) (add 495 (c1612 s h eq) (add 636 (c1611 s h eq) (add 447 (c1610 s h eq) (add 591 (c1613 s h eq) (add 639 (c1589 s h eq) (add 628 (c1108 s h eq) (add 592 (c1084 s h eq) (add 1582 (c1348 s h eq) (add 845 (c1475 s h eq) (add 490 (c252 s h eq) (add 1569 (c797 s h eq) (add 676 (c1526 s h eq) (add 790 (c1117 s h eq) (add 808 (c1118 s h eq) (add 826 (c1119 s h eq) (add 849 (c1120 s h eq) (add 1581 (c1122 s h eq) (add 1606 (c1124 s h eq) (add 1577 (c1126 s h eq) (add 1613 (c1127 s h eq) (add 1642 (c1125 s h eq) (add 1641 (c1123 s h eq) (add 874 (c1153 s h eq) (add 1605 (c1451 s h eq) (add 855 (c1121 s h eq) (add 856 (c1155 s h eq) (add 1032 (c1617 s h eq) (add 1653 (c930 s h eq) (add 0 (c1477 s h eq) (nil (present s))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1619 : Cut (present s) (2^1557 ||| 2^1654) (2^1664 ||| 2^1649 ||| 2^1643 ||| 2^1613 ||| 2^1595 ||| 2^1577) := propagate (add 1583 (c317 s h eq) (add 1571 (c746 s h eq) (add 1601 (c756 s h eq) (add 1607 (c757 s h eq) (add 1655 (c759 s h eq) (add 1661 (c760 s h eq) (add 1667 (c762 s h eq) (add 1790 (c764 s h eq) (add 1559 (c754 s h eq) (add 1748 (c763 s h eq) (add 0 (c1533 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1620 : Cut (present s) (2^1034) 138265073235097872253230185500501648895331247230667573990863179472433914139021969188706519812431107057323780900242994200162636307691301478317483169888781253568868176941355070244042983834520036664274399774205929649954945375300253990508988906396060080772775881822415994352327767345657551749542787655204852021067776 := propagate (add 801 (c522 s h eq) (add 802 (c574 s h eq) (add 844 (c1529 s h eq) (add 843 (c652 s h eq) (add 891 (c654 s h eq) (add 0 (c1528 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1621 : Cut (present s) (2^801 ||| 2^893) 92244128982622585015359972611655687875717964498500580178152328190039444291084887628741047727481031131062317052309271597291120590624656626372050060359502508943638427705061015824067148557775968149360268744091334658819263132259598252985346404030789953461234195959831501925951958958467243676068977692566306542321664 := propagate (add 802 (c531 s h eq) (add 844 (c706 s h eq) (add 0 (c1529 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1622 : Cut (present s) (2^893) 138265073235097872253230185500501648895331247230667573990863179472433914139021969188706519812431107057323780900242994200162636307691301478317483169888781253568868176941355070244042983834520036664274399774205929649954945375300253990508988906396060080772775881822415994352327767345657551749542787655204852021067776 := propagate (add 891 (c577 s h eq) (add 801 (c1621 s h eq) (add 843 (c1528 s h eq) (add 802 (c549 s h eq) (add 844 (c551 s h eq) (add 0 (c1529 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1623 : Cut (present s) 0 (2^1558 ||| 2^688 ||| 2^508) := propagate (add 509 (c1538 s h eq) (add 724 (c1577 s h eq) (add 833 (c1578 s h eq) (add 725 (c1586 s h eq) (add 593 (c1587 s h eq) (add 447 (c1610 s h eq) (add 845 (c1475 s h eq) (add 636 (c1611 s h eq) (add 495 (c1612 s h eq) (add 591 (c1613 s h eq) (add 639 (c1589 s h eq) (add 895 (c390 s h eq) (add 1664 (c420 s h eq) (add 1024 (c649 s h eq) (add 592 (c1084 s h eq) (add 628 (c1108 s h eq) (add 1582 (c1348 s h eq) (add 491 (c1618 s h eq) (add 677 (c1527 s h eq) (add 849 (c489 s h eq) (add 851 (c491 s h eq) (add 857 (c492 s h eq) (add 1581 (c493 s h eq) (add 790 (c496 s h eq) (add 808 (c497 s h eq) (add 826 (c498 s h eq) (add 1577 (c502 s h eq) (add 1595 (c503 s h eq) (add 1613 (c505 s h eq) (add 1606 (c982 s h eq) (add 490 (c1472 s h eq) (add 855 (c490 s h eq) (add 1643 (c506 s h eq) (add 1641 (c495 s h eq) (add 1569 (c254 s h eq) (add 1570 (c255 s h eq) (add 1642 (c258 s h eq) (add 1747 (c259 s h eq) (add 892 (c305 s h eq) (add 850 (c499 s h eq) (add 1649 (c507 s h eq) (add 1032 (c1427 s h eq) (add 1605 (c1394 s h eq) (add 1599 (c1395 s h eq) (add 856 (c500 s h eq) (add 874 (c501 s h eq) (add 939 (c1594 s h eq) (add 941 (c1600 s h eq) (add 1653 (c1604 s h eq) (add 1557 (c1531 s h eq) (add 1583 (c317 s h eq) (add 1654 (c1619 s h eq) (add 1600 (c1532 s h eq) (add 832 (c669 s h eq) (add 1601 (c673 s h eq) (add 1607 (c674 s h eq) (add 940 (c680 s h eq) (add 1033 (c688 s h eq) (add 1748 (c691 s h eq) (add 1790 (c694 s h eq) (add 916 (c698 s h eq) (add 831 (c687 s h eq) (add 1655 (c676 s h eq) (add 1559 (c670 s h eq) (add 898 (c708 s h eq) (add 1021 (c709 s h eq) (add 1034 (c1620 s h eq) (add 893 (c1622 s h eq) (add 803 (c1530 s h eq) (add 1661 (c646 s h eq) (add 1667 (c1150 s h eq) (add 1571 (c1533 s h eq) (add 0 (c1148 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1624 : Cut (present s) (2^688) (2^1558 ||| 2^491) := propagate (add 509 (c1538 s h eq) (add 1569 (c1261 s h eq) (add 1582 (c1263 s h eq) (add 1570 (c1262 s h eq) (add 1606 (c1273 s h eq) (add 1642 (c1274 s h eq) (add 1599 (c1609 s h eq) (add 1605 (c1290 s h eq) (add 939 (c1594 s h eq) (add 593 (c1256 s h eq) (add 677 (c1258 s h eq) (add 678 (c1561 s h eq) (add 489 (c1560 s h eq) (add 513 (c1575 s h eq) (add 723 (c1574 s h eq) (add 696 (c1572 s h eq) (add 1655 (c1298 s h eq) (add 1643 (c1297 s h eq) (add 687 (c1288 s h eq) (add 675 (c1287 s h eq) (add 639 (c1286 s h eq) (add 636 (c1285 s h eq) (add 627 (c1284 s h eq) (add 591 (c1283 s h eq) (add 507 (c1281 s h eq) (add 495 (c1280 s h eq) (add 874 (c1279 s h eq) (add 856 (c1278 s h eq) (add 850 (c1277 s h eq) (add 844 (c1276 s h eq) (add 1654 (c1275 s h eq) (add 1034 (c1272 s h eq) (add 1032 (c1271 s h eq) (add 849 (c1270 s h eq) (add 447 (c1269 s h eq) (add 405 (c1268 s h eq) (add 1571 (c1267 s h eq) (add 826 (c1266 s h eq) (add 808 (c1265 s h eq) (add 802 (c1264 s h eq) (add 803 (c1260 s h eq) (add 801 (c1259 s h eq) (add 833 (c1578 s h eq) (add 725 (c1527 s h eq) (add 941 (c1349 s h eq) (add 855 (c1029 s h eq) (add 891 (c1030 s h eq) (add 851 (c1032 s h eq) (add 857 (c1033 s h eq) (add 893 (c1034 s h eq) (add 1559 (c1040 s h eq) (add 1577 (c1041 s h eq) (add 1583 (c1042 s h eq) (add 1595 (c1043 s h eq) (add 1607 (c1044 s h eq) (add 459 (c1046 s h eq) (add 531 (c1050 s h eq) (add 892 (c1061 s h eq) (add 1747 (c1296 s h eq) (add 1661 (c1299 s h eq) (add 916 (c1301 s h eq) (add 940 (c1302 s h eq) (add 845 (c1530 s h eq) (add 417 (c1525 s h eq) (add 1600 (c1532 s h eq) (add 1649 (c385 s h eq) (add 843 (c1300 s h eq) (add 895 (c387 s h eq) (add 1664 (c417 s h eq) (add 1790 (c1303 s h eq) (add 790 (c667 s h eq) (add 832 (c669 s h eq) (add 1601 (c673 s h eq) (add 1613 (c675 s h eq) (add 1033 (c688 s h eq) (add 1748 (c691 s h eq) (add 831 (c1528 s h eq) (add 1667 (c1533 s h eq) (add 1021 (c379 s h eq) (add 1024 (c380 s h eq) (add 898 (c831 s h eq) (add 0 (c1529 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1625 : Cut (present s) (2^688) (2^1558) := propagate (add 833 (c1578 s h eq) (add 593 (c1256 s h eq) (add 677 (c1258 s h eq) (add 405 (c1268 s h eq) (add 447 (c1269 s h eq) (add 495 (c1280 s h eq) (add 507 (c1281 s h eq) (add 591 (c1283 s h eq) (add 627 (c1284 s h eq) (add 636 (c1285 s h eq) (add 639 (c1286 s h eq) (add 675 (c1287 s h eq) (add 687 (c1288 s h eq) (add 696 (c1572 s h eq) (add 723 (c1574 s h eq) (add 513 (c1575 s h eq) (add 489 (c1560 s h eq) (add 678 (c1561 s h eq) (add 491 (c1624 s h eq) (add 417 (c803 s h eq) (add 531 (c1282 s h eq) (add 459 (c1525 s h eq) (add 855 (c586 s h eq) (add 845 (c1422 s h eq) (add 0 (c1580 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1626 : Cut (present s) (2^491 ||| 2^627) (2^1558 ||| 2^845) := propagate (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 851 (c785 s h eq) (add 803 (c784 s h eq) (add 833 (c1578 s h eq) (add 941 (c911 s h eq) (add 1034 (c946 s h eq) (add 0 (c1530 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1627 : Cut (present s) (2^508 ||| 2^1034 ||| 2^1600) (2^939 ||| 2^895 ||| 2^855 ||| 2^831) := propagate (add 1033 (c953 s h eq) (add 1024 (c952 s h eq) (add 1021 (c951 s h eq) (add 898 (c939 s h eq) (add 832 (c936 s h eq) (add 826 (c935 s h eq) (add 1032 (c933 s h eq) (add 849 (c931 s h eq) (add 850 (c983 s h eq) (add 856 (c863 s h eq) (add 916 (c811 s h eq) (add 892 (c810 s h eq) (add 874 (c809 s h eq) (add 808 (c789 s h eq) (add 790 (c667 s h eq) (add 940 (c680 s h eq) (add 0 (c1620 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1628 : Cut (present s) (2^491 ||| 2^636) (2^1558 ||| 2^941 ||| 2^855 ||| 2^845) := propagate (add 1664 (c419 s h eq) (add 895 (c389 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 803 (c784 s h eq) (add 851 (c785 s h eq) (add 857 (c795 s h eq) (add 893 (c796 s h eq) (add 831 (c1357 s h eq) (add 1582 (c786 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1570 (c798 s h eq) (add 1599 (c1609 s h eq) (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1583 (c800 s h eq) (add 1569 (c797 s h eq) (add 833 (c1578 s h eq) (add 1654 (c1614 s h eq) (add 1034 (c1530 s h eq) (add 1613 (c773 s h eq) (add 1559 (c941 s h eq) (add 1577 (c942 s h eq) (add 1655 (c944 s h eq) (add 1605 (c948 s h eq) (add 939 (c1594 s h eq) (add 1600 (c1627 s h eq) (add 1747 (c1532 s h eq) (add 1571 (c887 s h eq) (add 1601 (c890 s h eq) (add 1667 (c895 s h eq) (add 1748 (c896 s h eq) (add 1790 (c897 s h eq) (add 0 (c1533 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1629 : Cut (present s) (2^1034) (2^1747 ||| 2^1570 ||| 2^1558 ||| 2^939 ||| 2^895 ||| 2^855 ||| 2^831) := propagate (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 1654 (c934 s h eq) (add 1600 (c1627 s h eq) (add 0 (c1532 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1630 : Cut (present s) (2^941 ||| 2^1654) (2^1599 ||| 2^1569 ||| 2^855) := propagate (add 1581 (c900 s h eq) (add 939 (c452 s h eq) (add 849 (c449 s h eq) (add 1605 (c740 s h eq) (add 1641 (c741 s h eq) (add 1032 (c749 s h eq) (add 0 (c1600 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1631 : Cut (present s) (2^491 ||| 2^636) (2^1558 ||| 2^855 ||| 2^845) := propagate (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1582 (c786 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1570 (c798 s h eq) (add 1599 (c1609 s h eq) (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1583 (c800 s h eq) (add 1569 (c797 s h eq) (add 1664 (c419 s h eq) (add 941 (c1628 s h eq) (add 1613 (c772 s h eq) (add 1559 (c903 s h eq) (add 1571 (c904 s h eq) (add 1577 (c905 s h eq) (add 1655 (c906 s h eq) (add 1748 (c909 s h eq) (add 1747 (c912 s h eq) (add 1667 (c908 s h eq) (add 1654 (c1630 s h eq) (add 1600 (c1532 s h eq) (add 1601 (c673 s h eq) (add 1790 (c694 s h eq) (add 0 (c1533 s h eq) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1632 : Cut (present s) (2^491 ||| 2^591) (2^1558 ||| 2^845) := propagate (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1583 (c800 s h eq) (add 1570 (c798 s h eq) (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 851 (c785 s h eq) (add 803 (c784 s h eq) (add 833 (c1578 s h eq) (add 1600 (c679 s h eq) (add 1654 (c750 s h eq) (add 941 (c910 s h eq) (add 1747 (c1532 s h eq) (add 1034 (c1530 s h eq) (add 1571 (c887 s h eq) (add 1577 (c888 s h eq) (add 1601 (c890 s h eq) (add 1664 (c894 s h eq) (add 1667 (c895 s h eq) (add 1748 (c896 s h eq) (add 1790 (c897 s h eq) (add 1613 (c773 s h eq) (add 1559 (c941 s h eq) (add 1655 (c944 s h eq) (add 0 (c1533 s h eq) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1633 : Cut (present s) (2^447 ||| 2^491) (2^1558 ||| 2^941 ||| 2^855 ||| 2^845) := propagate (add 1664 (c418 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1582 (c786 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1570 (c798 s h eq) (add 1599 (c1609 s h eq) (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1583 (c800 s h eq) (add 1569 (c797 s h eq) (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 850 (c983 s h eq) (add 856 (c863 s h eq) (add 892 (c810 s h eq) (add 874 (c809 s h eq) (add 808 (c789 s h eq) (add 851 (c785 s h eq) (add 803 (c784 s h eq) (add 833 (c1578 s h eq) (add 1034 (c1530 s h eq) (add 1613 (c773 s h eq) (add 1032 (c933 s h eq) (add 826 (c935 s h eq) (add 1559 (c941 s h eq) (add 1577 (c942 s h eq) (add 1655 (c944 s h eq) (add 1605 (c948 s h eq) (add 939 (c1594 s h eq) (add 1641 (c1608 s h eq) (add 1747 (c1597 s h eq) (add 1667 (c1011 s h eq) (add 1571 (c887 s h eq) (add 1601 (c890 s h eq) (add 1748 (c896 s h eq) (add 1790 (c897 s h eq) (add 0 (c1533 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1634 : Cut (present s) (2^491) (2^1558 ||| 2^855 ||| 2^845 ||| 2^639) := propagate (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1582 (c786 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1570 (c798 s h eq) (add 1599 (c1609 s h eq) (add 495 (c805 s h eq) (add 687 (c869 s h eq) (add 675 (c858 s h eq) (add 531 (c807 s h eq) (add 723 (c861 s h eq) (add 1649 (c943 s h eq) (add 678 (c859 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 489 (c804 s h eq) (add 405 (c802 s h eq) (add 1595 (c801 s h eq) (add 1583 (c800 s h eq) (add 1569 (c797 s h eq) (add 696 (c973 s h eq) (add 513 (c793 s h eq) (add 507 (c792 s h eq) (add 459 (c791 s h eq) (add 417 (c790 s h eq) (add 627 (c1626 s h eq) (add 636 (c1631 s h eq) (add 591 (c1632 s h eq) (add 447 (c1525 s h eq) (add 1664 (c418 s h eq) (add 941 (c1633 s h eq) (add 1613 (c772 s h eq) (add 1559 (c903 s h eq) (add 1571 (c904 s h eq) (add 1577 (c905 s h eq) (add 1655 (c906 s h eq) (add 1748 (c909 s h eq) (add 1747 (c912 s h eq) (add 1667 (c908 s h eq) (add 1654 (c1630 s h eq) (add 1600 (c1532 s h eq) (add 1601 (c673 s h eq) (add 1790 (c694 s h eq) (add 0 (c1533 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1635 : Cut (present s) (2^491 ||| 2^941) (2^1558 ||| 2^855) := propagate (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1582 (c786 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1570 (c798 s h eq) (add 1599 (c1609 s h eq) (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1583 (c800 s h eq) (add 1569 (c797 s h eq) (add 1613 (c772 s h eq) (add 1559 (c903 s h eq) (add 1571 (c904 s h eq) (add 1577 (c905 s h eq) (add 1655 (c906 s h eq) (add 1664 (c907 s h eq) (add 1748 (c909 s h eq) (add 1747 (c912 s h eq) (add 1667 (c908 s h eq) (add 1654 (c1630 s h eq) (add 1600 (c1532 s h eq) (add 1601 (c673 s h eq) (add 1790 (c694 s h eq) (add 0 (c1533 s h eq) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1636 : Cut (present s) (2^491 ||| 2^845 ||| 2^1559) (2^1747 ||| 2^1558) := propagate (add 1653 (c885 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1582 (c786 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1570 (c798 s h eq) (add 1599 (c1609 s h eq) (add 1569 (c797 s h eq) (add 850 (c983 s h eq) (add 856 (c863 s h eq) (add 916 (c811 s h eq) (add 892 (c810 s h eq) (add 874 (c809 s h eq) (add 808 (c789 s h eq) (add 1581 (c362 s h eq) (add 1605 (c825 s h eq) (add 1654 (c1436 s h eq) (add 1600 (c1532 s h eq) (add 790 (c667 s h eq) (add 832 (c669 s h eq) (add 940 (c680 s h eq) (add 1033 (c688 s h eq) (add 1032 (c872 s h eq) (add 1557 (c670 s h eq) (add 844 (c1447 s h eq) (add 1641 (c1531 s h eq) (add 802 (c339 s h eq) (add 895 (c823 s h eq) (add 826 (c875 s h eq) (add 898 (c828 s h eq) (add 1021 (c876 s h eq) (add 1024 (c877 s h eq) (add 0 (c1529 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1637 : Cut (present s) (2^1601) (2^1747 ||| 2^1570 ||| 2^1558) := propagate (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 1600 (c673 s h eq) (add 1654 (c756 s h eq) (add 0 (c1532 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1638 : Cut (present s) (2^491 ||| 2^845 ||| 2^1748) (2^1747 ||| 2^1558) := propagate (add 1570 (c798 s h eq) (add 1569 (c797 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 1600 (c691 s h eq) (add 1581 (c721 s h eq) (add 1654 (c1532 s h eq) (add 1605 (c740 s h eq) (add 0 (c1436 s h eq) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1639 : Cut (present s) (2^1790) (2^1747 ||| 2^1570 ||| 2^1558) := propagate (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 1600 (c694 s h eq) (add 1654 (c764 s h eq) (add 0 (c1532 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1640 : Cut (present s) (2^627 ||| 2^845) (2^1032 ||| 2^939 ||| 2^891 ||| 2^855 ||| 2^801) := propagate (add 849 (c364 s h eq) (add 831 (c384 s h eq) (add 843 (c690 s h eq) (add 0 (c1528 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1641 : Cut (present s) (2^491 ||| 2^1667) (2^1747 ||| 2^1558 ||| 2^855 ||| 2^639 ||| 2^636) := propagate (add 1569 (c797 s h eq) (add 845 (c1634 s h eq) (add 1653 (c885 s h eq) (add 939 (c1425 s h eq) (add 849 (c364 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 495 (c805 s h eq) (add 687 (c869 s h eq) (add 675 (c858 s h eq) (add 531 (c807 s h eq) (add 723 (c861 s h eq) (add 678 (c859 s h eq) (add 489 (c804 s h eq) (add 405 (c802 s h eq) (add 1570 (c798 s h eq) (add 696 (c973 s h eq) (add 513 (c793 s h eq) (add 507 (c792 s h eq) (add 459 (c791 s h eq) (add 417 (c790 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 801 (c783 s h eq) (add 1654 (c762 s h eq) (add 891 (c849 s h eq) (add 1600 (c1532 s h eq) (add 591 (c679 s h eq) (add 1032 (c872 s h eq) (add 627 (c1640 s h eq) (add 447 (c1525 s h eq) (add 831 (c685 s h eq) (add 843 (c1019 s h eq) (add 0 (c1528 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1642 : Cut (present s) (2^491 ||| 2^845 ||| 2^1655) (2^1747 ||| 2^1558) := propagate (add 1653 (c885 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1582 (c786 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1570 (c798 s h eq) (add 1599 (c1609 s h eq) (add 1569 (c797 s h eq) (add 1581 (c718 s h eq) (add 1654 (c759 s h eq) (add 1641 (c1008 s h eq) (add 1557 (c684 s h eq) (add 1600 (c1532 s h eq) (add 1605 (c1531 s h eq) (add 0 (c665 s h eq) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1643 : Cut (present s) (2^491 ||| 2^1571) (2^1747 ||| 2^1558 ||| 2^855 ||| 2^639 ||| 2^636) := propagate (add 1569 (c797 s h eq) (add 845 (c1634 s h eq) (add 1653 (c885 s h eq) (add 939 (c1425 s h eq) (add 849 (c364 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 495 (c805 s h eq) (add 687 (c869 s h eq) (add 675 (c858 s h eq) (add 531 (c807 s h eq) (add 723 (c861 s h eq) (add 678 (c859 s h eq) (add 489 (c804 s h eq) (add 405 (c802 s h eq) (add 1570 (c798 s h eq) (add 696 (c973 s h eq) (add 513 (c793 s h eq) (add 507 (c792 s h eq) (add 459 (c791 s h eq) (add 417 (c790 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 801 (c783 s h eq) (add 891 (c353 s h eq) (add 1654 (c746 s h eq) (add 1600 (c1532 s h eq) (add 591 (c679 s h eq) (add 1032 (c872 s h eq) (add 627 (c1640 s h eq) (add 447 (c1525 s h eq) (add 831 (c685 s h eq) (add 843 (c1019 s h eq) (add 0 (c1528 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1644 : Cut (present s) (2^491 ||| 2^1664) (2^1747 ||| 2^1558 ||| 2^855 ||| 2^639 ||| 2^636) := propagate (add 1569 (c797 s h eq) (add 845 (c1634 s h eq) (add 1653 (c885 s h eq) (add 939 (c1425 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 495 (c805 s h eq) (add 687 (c869 s h eq) (add 675 (c858 s h eq) (add 531 (c807 s h eq) (add 723 (c861 s h eq) (add 678 (c859 s h eq) (add 489 (c804 s h eq) (add 405 (c802 s h eq) (add 1570 (c798 s h eq) (add 696 (c973 s h eq) (add 513 (c793 s h eq) (add 507 (c792 s h eq) (add 459 (c791 s h eq) (add 417 (c790 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 801 (c783 s h eq) (add 447 (c418 s h eq) (add 1654 (c761 s h eq) (add 891 (c848 s h eq) (add 1600 (c1532 s h eq) (add 591 (c679 s h eq) (add 1032 (c872 s h eq) (add 627 (c1525 s h eq) (add 0 (c1640 s h eq) (nil (present s)))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1645 : Cut (present s) (2^491 ||| 2^845 ||| 2^1613) (2^1747 ||| 2^1558) := propagate (add 1570 (c798 s h eq) (add 1569 (c797 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 1600 (c675 s h eq) (add 1581 (c716 s h eq) (add 1654 (c1532 s h eq) (add 1605 (c740 s h eq) (add 0 (c1436 s h eq) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1646 : Cut (present s) (2^845 ||| 2^1654) (2^1581 ||| 2^1569) := propagate (add 1605 (c740 s h eq) (add 0 (c1436 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1647 : Cut (present s) (2^491) (2^1747 ||| 2^1558 ||| 2^855 ||| 2^639 ||| 2^636) := propagate (add 845 (c1634 s h eq) (add 1653 (c885 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1582 (c786 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1570 (c798 s h eq) (add 1599 (c1609 s h eq) (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1583 (c800 s h eq) (add 1569 (c797 s h eq) (add 1559 (c1636 s h eq) (add 1601 (c1637 s h eq) (add 1748 (c1638 s h eq) (add 1790 (c1639 s h eq) (add 1667 (c1641 s h eq) (add 1655 (c1642 s h eq) (add 1571 (c1643 s h eq) (add 1664 (c1644 s h eq) (add 1613 (c1645 s h eq) (add 1577 (c1533 s h eq) (add 1581 (c712 s h eq) (add 1641 (c1005 s h eq) (add 1654 (c1646 s h eq) (add 1600 (c1532 s h eq) (add 1605 (c665 s h eq) (add 1557 (c671 s h eq) (add 0 (c1531 s h eq) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1648 : Cut (present s) (2^491 ||| 2^508 ||| 2^845 ||| 2^1747) 0 := propagate (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1583 (c800 s h eq) (add 1571 (c887 s h eq) (add 1577 (c888 s h eq) (add 1601 (c890 s h eq) (add 1664 (c894 s h eq) (add 1667 (c895 s h eq) (add 1748 (c896 s h eq) (add 1790 (c897 s h eq) (add 1613 (c891 s h eq) (add 1655 (c893 s h eq) (add 1559 (c886 s h eq) (add 0 (c1533 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1649 : Cut (present s) (2^491 ||| 2^636 ||| 2^845 ||| 2^1571) (2^1558 ||| 2^855) := propagate (add 895 (c389 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1747 (c1648 s h eq) (add 1569 (c797 s h eq) (add 1653 (c885 s h eq) (add 939 (c1425 s h eq) (add 849 (c364 s h eq) (add 1570 (c798 s h eq) (add 850 (c983 s h eq) (add 856 (c863 s h eq) (add 916 (c811 s h eq) (add 892 (c810 s h eq) (add 874 (c809 s h eq) (add 808 (c789 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 801 (c783 s h eq) (add 891 (c353 s h eq) (add 802 (c703 s h eq) (add 1654 (c746 s h eq) (add 940 (c1165 s h eq) (add 1021 (c1166 s h eq) (add 898 (c1014 s h eq) (add 1600 (c1532 s h eq) (add 790 (c667 s h eq) (add 832 (c669 s h eq) (add 1033 (c688 s h eq) (add 1032 (c872 s h eq) (add 831 (c686 s h eq) (add 844 (c1447 s h eq) (add 843 (c1528 s h eq) (add 1024 (c402 s h eq) (add 826 (c862 s h eq) (add 0 (c1529 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1650 : Cut (present s) (2^491 ||| 2^636 ||| 2^845 ||| 2^1667) (2^1558 ||| 2^855) := propagate (add 895 (c389 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1747 (c1648 s h eq) (add 1569 (c797 s h eq) (add 1653 (c885 s h eq) (add 939 (c1425 s h eq) (add 849 (c364 s h eq) (add 1570 (c798 s h eq) (add 850 (c983 s h eq) (add 856 (c863 s h eq) (add 916 (c811 s h eq) (add 892 (c810 s h eq) (add 874 (c809 s h eq) (add 808 (c789 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 801 (c783 s h eq) (add 1654 (c762 s h eq) (add 898 (c831 s h eq) (add 802 (c817 s h eq) (add 891 (c849 s h eq) (add 1600 (c1532 s h eq) (add 790 (c667 s h eq) (add 832 (c669 s h eq) (add 940 (c680 s h eq) (add 1033 (c688 s h eq) (add 1032 (c872 s h eq) (add 831 (c686 s h eq) (add 844 (c1447 s h eq) (add 843 (c1528 s h eq) (add 1021 (c401 s h eq) (add 1024 (c402 s h eq) (add 826 (c862 s h eq) (add 0 (c1529 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1651 : Cut (present s) (2^491) (2^1558 ||| 2^855 ||| 2^639) := propagate (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1582 (c786 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1570 (c798 s h eq) (add 1599 (c1609 s h eq) (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1583 (c800 s h eq) (add 1569 (c797 s h eq) (add 845 (c1634 s h eq) (add 1653 (c885 s h eq) (add 1747 (c1648 s h eq) (add 1559 (c1636 s h eq) (add 1601 (c1637 s h eq) (add 1748 (c1638 s h eq) (add 1790 (c1639 s h eq) (add 1655 (c1642 s h eq) (add 1613 (c1645 s h eq) (add 636 (c1647 s h eq) (add 1664 (c419 s h eq) (add 1571 (c1649 s h eq) (add 1667 (c1650 s h eq) (add 1577 (c1533 s h eq) (add 1581 (c712 s h eq) (add 1641 (c1005 s h eq) (add 1654 (c1646 s h eq) (add 1600 (c1532 s h eq) (add 1605 (c665 s h eq) (add 1557 (c671 s h eq) (add 0 (c1531 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1652 : Cut (present s) (2^491 ||| 2^855) (2^1558) := propagate (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 851 (c785 s h eq) (add 803 (c784 s h eq) (add 833 (c1578 s h eq) (add 941 (c450 s h eq) (add 845 (c852 s h eq) (add 1034 (c932 s h eq) (add 0 (c1530 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1653 : Cut (present s) (2^491) (2^1558 ||| 2^845) := propagate (add 855 (c1652 s h eq) (add 639 (c1651 s h eq) (add 1664 (c420 s h eq) (add 895 (c390 s h eq) (add 941 (c1635 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1582 (c786 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1570 (c798 s h eq) (add 1599 (c1609 s h eq) (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1583 (c800 s h eq) (add 1569 (c797 s h eq) (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 851 (c785 s h eq) (add 803 (c784 s h eq) (add 833 (c1578 s h eq) (add 831 (c1357 s h eq) (add 1034 (c1530 s h eq) (add 1613 (c773 s h eq) (add 1559 (c941 s h eq) (add 1577 (c942 s h eq) (add 1655 (c944 s h eq) (add 1605 (c948 s h eq) (add 939 (c1594 s h eq) (add 1747 (c1629 s h eq) (add 1571 (c887 s h eq) (add 1601 (c890 s h eq) (add 1667 (c895 s h eq) (add 1748 (c896 s h eq) (add 1790 (c897 s h eq) (add 0 (c1533 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1654 : Cut (present s) (2^491 ||| 2^1571) (2^1558 ||| 2^831) := propagate (add 1569 (c797 s h eq) (add 845 (c1653 s h eq) (add 1653 (c885 s h eq) (add 939 (c1425 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1747 (c1648 s h eq) (add 849 (c364 s h eq) (add 855 (c1652 s h eq) (add 639 (c1651 s h eq) (add 1024 (c649 s h eq) (add 895 (c390 s h eq) (add 1570 (c798 s h eq) (add 850 (c983 s h eq) (add 856 (c863 s h eq) (add 916 (c811 s h eq) (add 892 (c810 s h eq) (add 874 (c809 s h eq) (add 808 (c789 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 801 (c783 s h eq) (add 891 (c353 s h eq) (add 802 (c703 s h eq) (add 1654 (c746 s h eq) (add 940 (c1165 s h eq) (add 1021 (c1166 s h eq) (add 898 (c1014 s h eq) (add 1600 (c1532 s h eq) (add 790 (c667 s h eq) (add 832 (c669 s h eq) (add 1033 (c688 s h eq) (add 1032 (c872 s h eq) (add 844 (c1447 s h eq) (add 843 (c1528 s h eq) (add 826 (c1529 s h eq) (add 0 (c862 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1655 : Cut (present s) (2^491) (2^1577 ||| 2^1558 ||| 2^831) := propagate (add 1571 (c1654 s h eq) (add 845 (c1653 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1747 (c1648 s h eq) (add 1613 (c1645 s h eq) (add 1655 (c1642 s h eq) (add 1570 (c798 s h eq) (add 1790 (c1639 s h eq) (add 1748 (c1638 s h eq) (add 1601 (c1637 s h eq) (add 1559 (c1636 s h eq) (add 1569 (c797 s h eq) (add 1653 (c885 s h eq) (add 939 (c1425 s h eq) (add 849 (c364 s h eq) (add 855 (c1652 s h eq) (add 639 (c1651 s h eq) (add 1024 (c649 s h eq) (add 1664 (c420 s h eq) (add 1582 (c786 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1599 (c1609 s h eq) (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1583 (c800 s h eq) (add 856 (c863 s h eq) (add 874 (c809 s h eq) (add 808 (c789 s h eq) (add 801 (c783 s h eq) (add 1667 (c1533 s h eq) (add 1581 (c720 s h eq) (add 1654 (c762 s h eq) (add 1641 (c1011 s h eq) (add 891 (c849 s h eq) (add 1600 (c1532 s h eq) (add 1605 (c665 s h eq) (add 790 (c667 s h eq) (add 1032 (c872 s h eq) (add 826 (c1450 s h eq) (add 843 (c1528 s h eq) (add 0 (c862 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1656 : Cut (present s) (2^491) (2^1558 ||| 2^831) := propagate (add 1569 (c797 s h eq) (add 845 (c1653 s h eq) (add 1653 (c885 s h eq) (add 939 (c1425 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1747 (c1648 s h eq) (add 849 (c364 s h eq) (add 855 (c1652 s h eq) (add 1570 (c798 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 801 (c783 s h eq) (add 1577 (c1655 s h eq) (add 1581 (c712 s h eq) (add 891 (c847 s h eq) (add 843 (c865 s h eq) (add 1654 (c1646 s h eq) (add 1032 (c1528 s h eq) (add 1600 (c1532 s h eq) (add 0 (c872 s h eq) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1657 : Cut (present s) (2^491) (2^1558) := propagate (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 1569 (c797 s h eq) (add 1570 (c798 s h eq) (add 855 (c1652 s h eq) (add 639 (c1651 s h eq) (add 845 (c1653 s h eq) (add 1747 (c1648 s h eq) (add 831 (c1656 s h eq) (add 1581 (c366 s h eq) (add 1600 (c687 s h eq) (add 1654 (c1646 s h eq) (add 0 (c1532 s h eq) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1658 : Cut (present s) (2^845 ||| 2^1654) (2^1581) := propagate (add 1569 (c737 s h eq) (add 1605 (c740 s h eq) (add 0 (c1436 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1659 : Cut (present s) (2^508 ||| 2^831 ||| 2^1600) (2^677) := propagate (add 687 (c391 s h eq) (add 627 (c384 s h eq) (add 495 (c377 s h eq) (add 1653 (c368 s h eq) (add 1581 (c366 s h eq) (add 696 (c973 s h eq) (add 513 (c793 s h eq) (add 507 (c792 s h eq) (add 459 (c791 s h eq) (add 417 (c790 s h eq) (add 593 (c663 s h eq) (add 1605 (c665 s h eq) (add 591 (c679 s h eq) (add 636 (c686 s h eq) (add 639 (c687 s h eq) (add 447 (c685 s h eq) (add 675 (c1557 s h eq) (add 723 (c1558 s h eq) (add 531 (c1566 s h eq) (add 489 (c1560 s h eq) (add 678 (c1561 s h eq) (add 405 (c1525 s h eq) (add 1557 (c995 s h eq) (add 0 (c1535 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1660 : Cut (present s) (2^831) (2^1747 ||| 2^1570 ||| 2^1558 ||| 2^677) := propagate (add 509 (c1538 s h eq) (add 491 (c1657 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 851 (c785 s h eq) (add 803 (c784 s h eq) (add 1581 (c366 s h eq) (add 857 (c540 s h eq) (add 1600 (c1659 s h eq) (add 1654 (c1532 s h eq) (add 593 (c734 s h eq) (add 845 (c1658 s h eq) (add 725 (c1527 s h eq) (add 893 (c1357 s h eq) (add 0 (c1034 s h eq) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1661 : Cut (present s) (2^1654) (2^1599 ||| 2^1558 ||| 2^855 ||| 2^831 ||| 2^677) := propagate (add 509 (c1538 s h eq) (add 491 (c1657 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 801 (c783 s h eq) (add 593 (c734 s h eq) (add 1569 (c737 s h eq) (add 1581 (c738 s h eq) (add 1605 (c740 s h eq) (add 1641 (c741 s h eq) (add 1653 (c742 s h eq) (add 849 (c748 s h eq) (add 1032 (c749 s h eq) (add 725 (c1527 s h eq) (add 939 (c1425 s h eq) (add 1557 (c1531 s h eq) (add 891 (c1030 s h eq) (add 843 (c752 s h eq) (add 0 (c1528 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1662 : Cut (present s) 0 (2^1747 ||| 2^1570 ||| 2^1558 ||| 2^855 ||| 2^677) := propagate (add 509 (c1538 s h eq) (add 491 (c1657 s h eq) (add 941 (c1349 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 850 (c983 s h eq) (add 696 (c973 s h eq) (add 856 (c863 s h eq) (add 916 (c811 s h eq) (add 892 (c810 s h eq) (add 874 (c809 s h eq) (add 513 (c793 s h eq) (add 507 (c792 s h eq) (add 459 (c791 s h eq) (add 417 (c790 s h eq) (add 808 (c789 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 851 (c785 s h eq) (add 803 (c784 s h eq) (add 801 (c783 s h eq) (add 833 (c1578 s h eq) (add 1599 (c1609 s h eq) (add 831 (c1660 s h eq) (add 1654 (c1661 s h eq) (add 1600 (c1532 s h eq) (add 593 (c663 s h eq) (add 1605 (c665 s h eq) (add 1653 (c666 s h eq) (add 790 (c667 s h eq) (add 832 (c669 s h eq) (add 591 (c679 s h eq) (add 940 (c680 s h eq) (add 1033 (c688 s h eq) (add 1032 (c872 s h eq) (add 675 (c1557 s h eq) (add 723 (c1558 s h eq) (add 687 (c1562 s h eq) (add 531 (c1566 s h eq) (add 495 (c1569 s h eq) (add 489 (c1560 s h eq) (add 678 (c1561 s h eq) (add 725 (c1527 s h eq) (add 939 (c1459 s h eq) (add 1581 (c710 s h eq) (add 891 (c1030 s h eq) (add 857 (c1033 s h eq) (add 893 (c1034 s h eq) (add 802 (c1039 s h eq) (add 447 (c1045 s h eq) (add 627 (c1052 s h eq) (add 636 (c1053 s h eq) (add 639 (c1054 s h eq) (add 405 (c1525 s h eq) (add 1034 (c945 s h eq) (add 1557 (c1535 s h eq) (add 826 (c1060 s h eq) (add 845 (c1530 s h eq) (add 849 (c364 s h eq) (add 843 (c1528 s h eq) (add 1021 (c401 s h eq) (add 1024 (c402 s h eq) (add 898 (c399 s h eq) (add 895 (c398 s h eq) (add 844 (c396 s h eq) (add 0 (c1529 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1663 : Cut (present s) (2^1570) (2^1558 ||| 2^677) := propagate (add 509 (c1538 s h eq) (add 491 (c1657 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 696 (c973 s h eq) (add 513 (c793 s h eq) (add 507 (c792 s h eq) (add 459 (c791 s h eq) (add 417 (c790 s h eq) (add 489 (c977 s h eq) (add 405 (c992 s h eq) (add 725 (c1037 s h eq) (add 593 (c1527 s h eq) (add 447 (c963 s h eq) (add 495 (c964 s h eq) (add 531 (c965 s h eq) (add 591 (c966 s h eq) (add 627 (c967 s h eq) (add 636 (c968 s h eq) (add 639 (c969 s h eq) (add 675 (c970 s h eq) (add 678 (c971 s h eq) (add 687 (c972 s h eq) (add 723 (c974 s h eq) (add 0 (c1525 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1664 : Cut (present s) (2^1747) (2^677 ||| 2^491) := propagate (add 509 (c1538 s h eq) (add 593 (c961 s h eq) (add 725 (c1296 s h eq) (add 0 (c1527 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1665 : Cut (present s) 0 (2^1558 ||| 2^677) := propagate (add 509 (c1538 s h eq) (add 491 (c1657 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 1570 (c1663 s h eq) (add 1747 (c1664 s h eq) (add 855 (c1662 s h eq) (add 725 (c1029 s h eq) (add 593 (c1527 s h eq) (add 1600 (c663 s h eq) (add 1654 (c734 s h eq) (add 0 (c1532 s h eq) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1666 : Cut (present s) (2^1654) (2^1599 ||| 2^1558) := propagate (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 677 (c1665 s h eq) (add 1605 (c980 s h eq) (add 1613 (c505 s h eq) (add 1595 (c503 s h eq) (add 1577 (c502 s h eq) (add 1581 (c493 s h eq) (add 1569 (c737 s h eq) (add 1641 (c741 s h eq) (add 1653 (c742 s h eq) (add 1649 (c758 s h eq) (add 1664 (c761 s h eq) (add 1643 (c781 s h eq) (add 1557 (c1619 s h eq) (add 0 (c1531 s h eq) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1667 : Cut (present s) (2^855) (2^1558) := propagate (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 677 (c1665 s h eq) (add 893 (c979 s h eq) (add 857 (c492 s h eq) (add 851 (c785 s h eq) (add 803 (c784 s h eq) (add 833 (c1578 s h eq) (add 941 (c450 s h eq) (add 845 (c997 s h eq) (add 1034 (c1022 s h eq) (add 0 (c1530 s h eq) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1668 : Cut (present s) (2^1034) (2^1747 ||| 2^1570 ||| 2^1558) := propagate (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 677 (c1665 s h eq) (add 1605 (c980 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 1599 (c1609 s h eq) (add 1654 (c1666 s h eq) (add 1600 (c1532 s h eq) (add 1653 (c666 s h eq) (add 939 (c1459 s h eq) (add 855 (c1667 s h eq) (add 831 (c541 s h eq) (add 895 (c938 s h eq) (add 0 (c1629 s h eq) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1669 : Cut (present s) (2^843 ||| 2^845 ||| 2^1600) (2^1558 ||| 2^802) := propagate (add 1033 (c688 s h eq) (add 940 (c680 s h eq) (add 832 (c669 s h eq) (add 677 (c1665 s h eq) (add 826 (c498 s h eq) (add 790 (c496 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 850 (c983 s h eq) (add 856 (c863 s h eq) (add 916 (c811 s h eq) (add 892 (c810 s h eq) (add 874 (c809 s h eq) (add 808 (c789 s h eq) (add 1021 (c401 s h eq) (add 1024 (c402 s h eq) (add 898 (c399 s h eq) (add 895 (c398 s h eq) (add 844 (c396 s h eq) (add 0 (c1529 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1670 : Cut (present s) (2^831 ||| 2^1600) (2^1558 ||| 2^405) := propagate (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 677 (c1665 s h eq) (add 531 (c986 s h eq) (add 495 (c985 s h eq) (add 489 (c984 s h eq) (add 723 (c518 s h eq) (add 687 (c516 s h eq) (add 678 (c515 s h eq) (add 675 (c514 s h eq) (add 636 (c513 s h eq) (add 627 (c512 s h eq) (add 591 (c511 s h eq) (add 696 (c973 s h eq) (add 513 (c793 s h eq) (add 507 (c792 s h eq) (add 459 (c791 s h eq) (add 417 (c790 s h eq) (add 639 (c687 s h eq) (add 447 (c685 s h eq) (add 0 (c1525 s h eq) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1671 : Cut (present s) (2^447 ||| 2^843) (2^1747 ||| 2^1570 ||| 2^1558) := propagate (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 677 (c1665 s h eq) (add 1605 (c980 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 1599 (c1609 s h eq) (add 1654 (c1666 s h eq) (add 1600 (c1532 s h eq) (add 1653 (c666 s h eq) (add 939 (c1459 s h eq) (add 1032 (c872 s h eq) (add 855 (c1667 s h eq) (add 893 (c979 s h eq) (add 826 (c498 s h eq) (add 857 (c492 s h eq) (add 850 (c983 s h eq) (add 856 (c863 s h eq) (add 892 (c810 s h eq) (add 874 (c809 s h eq) (add 808 (c789 s h eq) (add 803 (c784 s h eq) (add 845 (c1019 s h eq) (add 941 (c1597 s h eq) (add 0 (c1021 s h eq) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1672 : Cut (present s) (2^843 ||| 2^941 ||| 2^1600) (2^1558 ||| 2^1024 ||| 2^1021 ||| 2^898 ||| 2^895) := propagate (add 1033 (c688 s h eq) (add 940 (c680 s h eq) (add 832 (c669 s h eq) (add 677 (c1665 s h eq) (add 826 (c498 s h eq) (add 790 (c496 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 850 (c983 s h eq) (add 856 (c863 s h eq) (add 916 (c811 s h eq) (add 892 (c810 s h eq) (add 874 (c809 s h eq) (add 808 (c789 s h eq) (add 802 (c573 s h eq) (add 844 (c651 s h eq) (add 0 (c1529 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1673 : Cut (present s) (2^843 ||| 2^845 ||| 2^1600) (2^1558) := propagate (add 802 (c1669 s h eq) (add 0 (c393 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1674 : Cut (present s) 0 (2^1747 ||| 2^1570 ||| 2^1558 ||| 2^405) := propagate (add 1034 (c1668 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 677 (c1665 s h eq) (add 1605 (c980 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 1599 (c1609 s h eq) (add 1654 (c1666 s h eq) (add 1600 (c1532 s h eq) (add 1653 (c666 s h eq) (add 939 (c1459 s h eq) (add 1032 (c872 s h eq) (add 855 (c1667 s h eq) (add 531 (c986 s h eq) (add 495 (c985 s h eq) (add 489 (c984 s h eq) (add 893 (c979 s h eq) (add 891 (c978 s h eq) (add 723 (c518 s h eq) (add 687 (c516 s h eq) (add 678 (c515 s h eq) (add 675 (c514 s h eq) (add 636 (c513 s h eq) (add 627 (c512 s h eq) (add 591 (c511 s h eq) (add 857 (c492 s h eq) (add 849 (c489 s h eq) (add 696 (c973 s h eq) (add 513 (c793 s h eq) (add 507 (c792 s h eq) (add 459 (c791 s h eq) (add 417 (c790 s h eq) (add 851 (c785 s h eq) (add 803 (c784 s h eq) (add 801 (c783 s h eq) (add 833 (c1578 s h eq) (add 831 (c1670 s h eq) (add 843 (c1528 s h eq) (add 447 (c1671 s h eq) (add 639 (c1525 s h eq) (add 895 (c390 s h eq) (add 1024 (c649 s h eq) (add 898 (c708 s h eq) (add 1021 (c709 s h eq) (add 941 (c1672 s h eq) (add 845 (c1530 s h eq) (add 0 (c1673 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1675 : Cut (present s) 0 (2^1747 ||| 2^1570 ||| 2^1558) := propagate (add 855 (c1667 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 677 (c1665 s h eq) (add 1605 (c980 s h eq) (add 893 (c979 s h eq) (add 891 (c978 s h eq) (add 1581 (c493 s h eq) (add 857 (c492 s h eq) (add 849 (c489 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1582 (c786 s h eq) (add 851 (c785 s h eq) (add 803 (c784 s h eq) (add 801 (c783 s h eq) (add 833 (c1578 s h eq) (add 1599 (c1609 s h eq) (add 1654 (c1666 s h eq) (add 1600 (c1532 s h eq) (add 1653 (c666 s h eq) (add 1032 (c872 s h eq) (add 939 (c1459 s h eq) (add 1034 (c1668 s h eq) (add 405 (c1674 s h eq) (add 1641 (c725 s h eq) (add 1569 (c987 s h eq) (add 1557 (c1535 s h eq) (add 941 (c1600 s h eq) (add 831 (c995 s h eq) (add 845 (c1530 s h eq) (add 843 (c1528 s h eq) (add 0 (c1673 s h eq) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1676 : Cut (present s) (2^843 ||| 2^1570) (2^1558) := propagate (add 941 (c901 s h eq) (add 898 (c829 s h eq) (add 895 (c824 s h eq) (add 855 (c1667 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 677 (c1665 s h eq) (add 1605 (c980 s h eq) (add 893 (c979 s h eq) (add 826 (c498 s h eq) (add 790 (c496 s h eq) (add 857 (c492 s h eq) (add 849 (c489 s h eq) (add 850 (c983 s h eq) (add 856 (c863 s h eq) (add 916 (c811 s h eq) (add 892 (c810 s h eq) (add 874 (c809 s h eq) (add 808 (c789 s h eq) (add 851 (c785 s h eq) (add 803 (c784 s h eq) (add 833 (c1578 s h eq) (add 1653 (c301 s h eq) (add 845 (c1018 s h eq) (add 939 (c1459 s h eq) (add 831 (c1357 s h eq) (add 1034 (c1530 s h eq) (add 1032 (c933 s h eq) (add 832 (c936 s h eq) (add 1021 (c951 s h eq) (add 1024 (c952 s h eq) (add 1033 (c953 s h eq) (add 940 (c950 s h eq) (add 0 (c1620 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1677 : Cut (present s) (2^939) (2^1605 ||| 2^1569) := propagate (add 1557 (c677 s h eq) (add 1599 (c956 s h eq) (add 1653 (c958 s h eq) (add 0 (c1402 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1678 : Cut (present s) (2^1032) (2^1569 ||| 2^1558) := propagate (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 677 (c1665 s h eq) (add 1605 (c980 s h eq) (add 1581 (c493 s h eq) (add 1641 (c728 s h eq) (add 1653 (c930 s h eq) (add 0 (c1477 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1679 : Cut (present s) (2^1570) (2^1558) := propagate (add 855 (c1667 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 677 (c1665 s h eq) (add 1605 (c980 s h eq) (add 893 (c979 s h eq) (add 891 (c978 s h eq) (add 826 (c498 s h eq) (add 790 (c496 s h eq) (add 857 (c492 s h eq) (add 849 (c489 s h eq) (add 850 (c983 s h eq) (add 856 (c863 s h eq) (add 916 (c811 s h eq) (add 892 (c810 s h eq) (add 874 (c809 s h eq) (add 808 (c789 s h eq) (add 851 (c785 s h eq) (add 803 (c784 s h eq) (add 801 (c783 s h eq) (add 802 (c813 s h eq) (add 895 (c824 s h eq) (add 898 (c829 s h eq) (add 1569 (c1181 s h eq) (add 843 (c1676 s h eq) (add 939 (c1677 s h eq) (add 1032 (c1678 s h eq) (add 831 (c1528 s h eq) (add 832 (c372 s h eq) (add 1021 (c379 s h eq) (add 1024 (c380 s h eq) (add 1033 (c381 s h eq) (add 845 (c1357 s h eq) (add 844 (c373 s h eq) (add 940 (c378 s h eq) (add 0 (c1529 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1680 : Cut (present s) (2^845) (2^1558) := propagate (add 677 (c1665 s h eq) (add 849 (c489 s h eq) (add 855 (c1667 s h eq) (add 1570 (c1679 s h eq) (add 1747 (c1675 s h eq) (add 939 (c880 s h eq) (add 1569 (c882 s h eq) (add 1032 (c1678 s h eq) (add 1653 (c1604 s h eq) (add 1790 (c897 s h eq) (add 1748 (c896 s h eq) (add 1667 (c895 s h eq) (add 1664 (c894 s h eq) (add 1649 (c892 s h eq) (add 1601 (c890 s h eq) (add 1583 (c889 s h eq) (add 1571 (c887 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 1582 (c786 s h eq) (add 1642 (c788 s h eq) (add 1606 (c787 s h eq) (add 1599 (c1609 s h eq) (add 1661 (c1024 s h eq) (add 1607 (c1020 s h eq) (add 1605 (c980 s h eq) (add 1613 (c505 s h eq) (add 1595 (c503 s h eq) (add 1577 (c502 s h eq) (add 1581 (c493 s h eq) (add 1655 (c893 s h eq) (add 1557 (c881 s h eq) (add 1559 (c886 s h eq) (add 1641 (c1531 s h eq) (add 1643 (c1533 s h eq) (add 0 (c1006 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1681 : Cut (present s) 0 (2^1558) := propagate (add 833 (c1578 s h eq) (add 688 (c1625 s h eq) (add 508 (c1623 s h eq) (add 801 (c783 s h eq) (add 803 (c784 s h eq) (add 851 (c785 s h eq) (add 808 (c789 s h eq) (add 874 (c809 s h eq) (add 892 (c810 s h eq) (add 916 (c811 s h eq) (add 856 (c863 s h eq) (add 850 (c983 s h eq) (add 677 (c1665 s h eq) (add 849 (c489 s h eq) (add 857 (c492 s h eq) (add 790 (c496 s h eq) (add 826 (c498 s h eq) (add 891 (c978 s h eq) (add 893 (c979 s h eq) (add 855 (c1667 s h eq) (add 1570 (c1679 s h eq) (add 1747 (c1675 s h eq) (add 939 (c880 s h eq) (add 1569 (c882 s h eq) (add 941 (c912 s h eq) (add 844 (c1158 s h eq) (add 1032 (c1678 s h eq) (add 845 (c1680 s h eq) (add 831 (c1357 s h eq) (add 1034 (c1530 s h eq) (add 843 (c1528 s h eq) (add 802 (c574 s h eq) (add 832 (c936 s h eq) (add 895 (c938 s h eq) (add 898 (c939 s h eq) (add 1021 (c951 s h eq) (add 1024 (c952 s h eq) (add 1033 (c953 s h eq) (add 940 (c950 s h eq) (add 0 (c1529 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1682 : Cut (present s) (2^1581) 0 := propagate (add 1558 (c1681 s h eq) (add 0 (c263 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1683 : Cut (present s) (2^1583) 0 := propagate (add 1558 (c1681 s h eq) (add 0 (c265 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1684 : Cut (present s) (2^939) 0 := propagate (add 1558 (c1681 s h eq) (add 0 (c268 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1685 : Cut (present s) (2^1032) 0 := propagate (add 1558 (c1681 s h eq) (add 0 (c269 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1686 : Cut (present s) (2^916) 0 := propagate (add 1558 (c1681 s h eq) (add 0 (c547 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1687 : Cut (present s) (2^22) 0 := propagate (add 1558 (c1681 s h eq) (add 0 (c598 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1688 : Cut (present s) (2^148) 0 := propagate (add 1558 (c1681 s h eq) (add 0 (c623 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1689 : Cut (present s) (2^1653) (2^855) := propagate (add 1032 (c1685 s h eq) (add 939 (c1684 s h eq) (add 849 (c345 s h eq) (add 0 (c1604 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1690 : Cut (present s) (2^790 ||| 2^1613) (2^1605 ||| 2^1569) := propagate (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 1558 (c1681 s h eq) (add 1581 (c1682 s h eq) (add 855 (c768 s h eq) (add 849 (c767 s h eq) (add 1653 (c1604 s h eq) (add 1599 (c411 s h eq) (add 1641 (c338 s h eq) (add 1557 (c405 s h eq) (add 0 (c1531 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1691 : Cut (present s) (2^1613) (2^1605 ||| 2^1569 ||| 2^831) := propagate (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 1558 (c1681 s h eq) (add 916 (c1686 s h eq) (add 509 (c1538 s h eq) (add 724 (c1577 s h eq) (add 833 (c296 s h eq) (add 891 (c355 s h eq) (add 893 (c560 s h eq) (add 801 (c766 s h eq) (add 849 (c767 s h eq) (add 855 (c768 s h eq) (add 803 (c769 s h eq) (add 851 (c770 s h eq) (add 857 (c771 s h eq) (add 941 (c772 s h eq) (add 1034 (c773 s h eq) (add 676 (c1127 s h eq) (add 845 (c1530 s h eq) (add 843 (c1528 s h eq) (add 850 (c374 s h eq) (add 490 (c1442 s h eq) (add 628 (c1458 s h eq) (add 1021 (c401 s h eq) (add 1024 (c402 s h eq) (add 802 (c393 s h eq) (add 898 (c399 s h eq) (add 895 (c398 s h eq) (add 844 (c396 s h eq) (add 832 (c395 s h eq) (add 1033 (c403 s h eq) (add 856 (c397 s h eq) (add 826 (c862 s h eq) (add 808 (c394 s h eq) (add 940 (c569 s h eq) (add 892 (c1164 s h eq) (add 790 (c1690 s h eq) (add 874 (c1529 s h eq) (add 508 (c809 s h eq) (add 688 (c1279 s h eq) (add 447 (c1475 s h eq) (add 592 (c1526 s h eq) (add 0 (c1067 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1692 : Cut (present s) (2^845 ||| 2^874) 0 := propagate (add 509 (c1538 s h eq) (add 724 (c1577 s h eq) (add 688 (c1279 s h eq) (add 508 (c809 s h eq) (add 593 (c1587 s h eq) (add 725 (c1586 s h eq) (add 490 (c1442 s h eq) (add 447 (c1475 s h eq) (add 677 (c1472 s h eq) (add 592 (c1067 s h eq) (add 628 (c1101 s h eq) (add 491 (c1527 s h eq) (add 676 (c1526 s h eq) (add 0 (c1153 s h eq) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1693 : Cut (present s) (2^592) (2^1653 ||| 2^1605 ||| 2^1569) := propagate (add 1558 (c1681 s h eq) (add 1581 (c1682 s h eq) (add 1599 (c1069 s h eq) (add 1641 (c1071 s h eq) (add 1557 (c1078 s h eq) (add 0 (c1531 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1694 : Cut (present s) (2^874) (2^592 ||| 2^490) := propagate (add 509 (c1538 s h eq) (add 724 (c1577 s h eq) (add 845 (c1692 s h eq) (add 688 (c1279 s h eq) (add 508 (c809 s h eq) (add 593 (c1587 s h eq) (add 725 (c1586 s h eq) (add 803 (c1144 s h eq) (add 941 (c916 s h eq) (add 893 (c552 s h eq) (add 677 (c1472 s h eq) (add 491 (c1527 s h eq) (add 851 (c794 s h eq) (add 857 (c795 s h eq) (add 676 (c1153 s h eq) (add 628 (c1526 s h eq) (add 833 (c1094 s h eq) (add 1034 (c1100 s h eq) (add 0 (c1530 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1695 : Cut (present s) (2^490 ||| 2^874) 0 := propagate (add 509 (c1538 s h eq) (add 688 (c1279 s h eq) (add 508 (c809 s h eq) (add 593 (c1587 s h eq) (add 725 (c1586 s h eq) (add 491 (c252 s h eq) (add 677 (c501 s h eq) (add 0 (c1527 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1696 : Cut (present s) (2^592) (2^1605 ||| 2^1569) := propagate (add 1653 (c1072 s h eq) (add 0 (c1693 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1697 : Cut (present s) (2^491 ||| 2^628) (2^723 ||| 2^688 ||| 2^687 ||| 2^675 ||| 2^592 ||| 2^508) := propagate (add 724 (c1577 s h eq) (add 509 (c1538 s h eq) (add 495 (c1612 s h eq) (add 591 (c1613 s h eq) (add 636 (c1611 s h eq) (add 531 (c1579 s h eq) (add 696 (c860 s h eq) (add 678 (c859 s h eq) (add 513 (c806 s h eq) (add 489 (c804 s h eq) (add 417 (c803 s h eq) (add 405 (c802 s h eq) (add 833 (c1094 s h eq) (add 447 (c1101 s h eq) (add 459 (c1102 s h eq) (add 627 (c1106 s h eq) (add 639 (c1108 s h eq) (add 845 (c1475 s h eq) (add 507 (c1525 s h eq) (add 0 (c1581 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1698 : Cut (present s) (2^491 ||| 2^676 ||| 2^1034) (2^1024 ||| 2^1021 ||| 2^898 ||| 2^895 ||| 2^874 ||| 2^831 ||| 2^826) := propagate (add 1558 (c1681 s h eq) (add 1032 (c1685 s h eq) (add 939 (c1684 s h eq) (add 916 (c1686 s h eq) (add 856 (c1155 s h eq) (add 855 (c1121 s h eq) (add 849 (c1120 s h eq) (add 808 (c1118 s h eq) (add 790 (c1117 s h eq) (add 801 (c522 s h eq) (add 832 (c936 s h eq) (add 850 (c937 s h eq) (add 1033 (c953 s h eq) (add 891 (c1358 s h eq) (add 892 (c434 s h eq) (add 940 (c438 s h eq) (add 0 (c1620 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1699 : Cut (present s) (2^941) (2^855 ||| 2^849 ||| 2^831) := propagate (add 1558 (c1681 s h eq) (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 801 (c446 s h eq) (add 891 (c451 s h eq) (add 843 (c448 s h eq) (add 0 (c1528 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1700 : Cut (present s) (2^491) 400579618444661908845402754415172600283125292303474607449701500284156185077407334666565353948555691798551880737324127132773532111204063389925832496766209334961910067697181403330726296585168242774040755551986767161127863801024772930959029701946457065326680091638824389949635165734280109735702469929839853493570275191134043195685265906608926593954953465728290283987491628008382403544683319326495139874109462698431318020248779145717318987635085106322946443787349254358214689849616348983754476300009472 := propagate (add 1581 (c1682 s h eq) (add 1558 (c1681 s h eq) (add 1583 (c1683 s h eq) (add 1649 (c943 s h eq) (add 696 (c860 s h eq) (add 678 (c859 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 513 (c806 s h eq) (add 489 (c804 s h eq) (add 417 (c803 s h eq) (add 405 (c802 s h eq) (add 1595 (c801 s h eq) (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 851 (c794 s h eq) (add 459 (c1580 s h eq) (add 803 (c1530 s h eq) (add 1571 (c1148 s h eq) (add 1667 (c1150 s h eq) (add 1557 (c1141 s h eq) (add 1599 (c1531 s h eq) (add 1601 (c409 s h eq) (add 1748 (c413 s h eq) (add 1790 (c414 s h eq) (add 1559 (c326 s h eq) (add 1655 (c584 s h eq) (add 1664 (c1533 s h eq) (add 447 (c418 s h eq) (add 639 (c420 s h eq) (add 0 (c1525 s h eq) (nil (present s)))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1701 : Cut (present s) (2^491 ||| 2^833) 400579618444297672729622400001645422542300574054999416280578067104451510993823304494857805053413928459687863579856082201528344634652423472919350810407649508905090455556681946633762238137302781055950011450011503964776114470233361597387393822236787753483235158622863784030673629720371460102314091931190591675465076108825543754066254151501441222661158904153032771053464945501818986319741028792726305039990861754841590576639805544728469625959071651138371041241437341125018405269953484157201051757314048 := propagate (add 1558 (c1681 s h eq) (add 1581 (c1682 s h eq) (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 1649 (c943 s h eq) (add 696 (c860 s h eq) (add 678 (c859 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 513 (c806 s h eq) (add 489 (c804 s h eq) (add 417 (c803 s h eq) (add 405 (c802 s h eq) (add 1595 (c801 s h eq) (add 1613 (c1691 s h eq) (add 1655 (c299 s h eq) (add 1557 (c1512 s h eq) (add 1599 (c1531 s h eq) (add 447 (c328 s h eq) (add 639 (c332 s h eq) (add 459 (c1525 s h eq) (add 891 (c426 s h eq) (add 801 (c585 s h eq) (add 843 (c594 s h eq) (add 0 (c1528 s h eq) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1702 : Cut (present s) (2^491) (2^1653 ||| 2^1605 ||| 2^1569 ||| 2^1024 ||| 2^1021 ||| 2^898 ||| 2^895 ||| 2^831 ||| 2^826 ||| 2^688 ||| 2^508 ||| 2^490) := propagate (add 724 (c1577 s h eq) (add 509 (c1538 s h eq) (add 1581 (c1682 s h eq) (add 1558 (c1681 s h eq) (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 916 (c1686 s h eq) (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 592 (c1696 s h eq) (add 874 (c1694 s h eq) (add 1613 (c1691 s h eq) (add 531 (c1579 s h eq) (add 636 (c1611 s h eq) (add 591 (c1613 s h eq) (add 675 (c1582 s h eq) (add 723 (c1583 s h eq) (add 687 (c1584 s h eq) (add 495 (c1612 s h eq) (add 628 (c1697 s h eq) (add 676 (c1526 s h eq) (add 790 (c1117 s h eq) (add 808 (c1118 s h eq) (add 849 (c1120 s h eq) (add 1577 (c1126 s h eq) (add 627 (c1132 s h eq) (add 1641 (c1123 s h eq) (add 507 (c1129 s h eq) (add 855 (c1121 s h eq) (add 856 (c1155 s h eq) (add 1034 (c1698 s h eq) (add 941 (c1699 s h eq) (add 833 (c1701 s h eq) (add 845 (c1700 s h eq) (add 850 (c374 s h eq) (add 1655 (c445 s h eq) (add 447 (c1475 s h eq) (add 844 (c1447 s h eq) (add 1557 (c1512 s h eq) (add 1664 (c418 s h eq) (add 1599 (c1531 s h eq) (add 1033 (c325 s h eq) (add 1601 (c409 s h eq) (add 1748 (c413 s h eq) (add 1790 (c414 s h eq) (add 1559 (c326 s h eq) (add 843 (c567 s h eq) (add 802 (c1453 s h eq) (add 832 (c535 s h eq) (add 801 (c1452 s h eq) (add 891 (c1528 s h eq) (add 892 (c1448 s h eq) (add 940 (c438 s h eq) (add 0 (c1529 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1703 : Cut (present s) (2^491 ||| 2^688) (2^1653 ||| 2^1605 ||| 2^1569 ||| 2^831) := propagate (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 1581 (c1682 s h eq) (add 1558 (c1681 s h eq) (add 696 (c860 s h eq) (add 678 (c859 s h eq) (add 513 (c806 s h eq) (add 489 (c804 s h eq) (add 417 (c803 s h eq) (add 405 (c802 s h eq) (add 801 (c1259 s h eq) (add 447 (c1269 s h eq) (add 849 (c1270 s h eq) (add 495 (c1280 s h eq) (add 507 (c1281 s h eq) (add 591 (c1283 s h eq) (add 627 (c1284 s h eq) (add 636 (c1285 s h eq) (add 639 (c1286 s h eq) (add 675 (c1287 s h eq) (add 687 (c1288 s h eq) (add 1641 (c1291 s h eq) (add 723 (c1574 s h eq) (add 531 (c1282 s h eq) (add 459 (c1525 s h eq) (add 891 (c426 s h eq) (add 855 (c586 s h eq) (add 845 (c1422 s h eq) (add 843 (c1528 s h eq) (add 833 (c1580 s h eq) (add 1599 (c594 s h eq) (add 1577 (c1701 s h eq) (add 1557 (c1531 s h eq) (add 0 (c857 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1704 : Cut (present s) (2^491 ||| 2^833) 400579618444297694960825338215587787219537045879845410029906057155157882176480948862118041862901812913293338241946437319992255641397148389169312927074319390088193147519962901341826947206178879742350556413597071807441011889253051389874119604625994437430075924493329256559768087930804116870829229148585798486858892326603366356024303189618772759008714818673218172141865920382548213801609376025984534374919823409073697387642901711228264220088358721044919513815818202904278241260887448207753844273184768 := propagate (add 1581 (c1682 s h eq) (add 1558 (c1681 s h eq) (add 627 (c300 s h eq) (add 855 (c285 s h eq) (add 1577 (c1701 s h eq) (add 1557 (c1531 s h eq) (add 0 (c857 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1705 : Cut (present s) (2^491 ||| 2^833) 400481844556466504496780319143314144152029053874992430214409246953279961213909327798966831551813648453245291708414438028941866302203019450182475713021486677401006688987356040715520405065648514166038381648483390692907176375475732262217131578398161034724309329543979999428405123293362414120347768723778988185137548692633907237553635835003652066830990803813255215052543220296919441853248577989952966918000205507004892263235023451915280849182714130268480956131328303680865742546559447703347561804857344 := propagate (add 1558 (c1681 s h eq) (add 1583 (c1683 s h eq) (add 1748 (c322 s h eq) (add 627 (c300 s h eq) (add 1655 (c299 s h eq) (add 1601 (c294 s h eq) (add 1649 (c943 s h eq) (add 696 (c860 s h eq) (add 678 (c859 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 513 (c806 s h eq) (add 489 (c804 s h eq) (add 417 (c803 s h eq) (add 405 (c802 s h eq) (add 1595 (c801 s h eq) (add 1613 (c1691 s h eq) (add 639 (c1525 s h eq) (add 1664 (c420 s h eq) (add 1599 (c332 s h eq) (add 1667 (c1025 s h eq) (add 1790 (c1026 s h eq) (add 1641 (c1704 s h eq) (add 1577 (c1005 s h eq) (add 1559 (c363 s h eq) (add 1571 (c1004 s h eq) (add 0 (c1533 s h eq) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1706 : Cut (present s) (2^591) (2^1653 ||| 2^1605 ||| 2^1569) := propagate (add 1558 (c1681 s h eq) (add 1581 (c1682 s h eq) (add 1599 (c330 s h eq) (add 1641 (c733 s h eq) (add 1557 (c320 s h eq) (add 0 (c1531 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1707 : Cut (present s) (2^491 ||| 2^833) 400579618444297672729617099668565477211130013121163252120288801086238222467369401985276506978325693420902050154961728577015495070872456516615784699432329731895684796713557841560534407895970891376997707241053552289475631251711137757171321572157148149609308437403349307002543142869355266849474761511034873052373869822922221999487939076874995224074579716942360613182670887908016979393050653438406589221258997086149738654990229123908663808135265611327187055319679582039214564126517107231380069758795776 := propagate (add 1558 (c1681 s h eq) (add 1577 (c1701 s h eq) (add 1599 (c1704 s h eq) (add 0 (c866 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1708 : Cut (present s) (2^491 ||| 2^833) (2^1605 ||| 2^849 ||| 2^723 ||| 2^687 ||| 2^675 ||| 2^636 ||| 2^531 ||| 2^507 ||| 2^495) := propagate (add 1558 (c1681 s h eq) (add 1583 (c1683 s h eq) (add 831 (c284 s h eq) (add 855 (c285 s h eq) (add 1653 (c1689 s h eq) (add 1569 (c797 s h eq) (add 688 (c1703 s h eq) (add 591 (c1706 s h eq) (add 1748 (c322 s h eq) (add 1024 (c313 s h eq) (add 1021 (c312 s h eq) (add 627 (c300 s h eq) (add 1655 (c299 s h eq) (add 1613 (c296 s h eq) (add 1601 (c294 s h eq) (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 490 (c252 s h eq) (add 1641 (c1707 s h eq) (add 1577 (c1005 s h eq) (add 1664 (c1010 s h eq) (add 1667 (c1011 s h eq) (add 826 (c875 s h eq) (add 1559 (c363 s h eq) (add 1571 (c1004 s h eq) (add 895 (c823 s h eq) (add 898 (c828 s h eq) (add 508 (c1702 s h eq) (add 1790 (c1533 s h eq) (add 459 (c791 s h eq) (add 447 (c1012 s h eq) (add 0 (c1705 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1709 : Cut (present s) (2^491 ||| 2^507) (2^688 ||| 2^628 ||| 2^592) := propagate (add 724 (c1577 s h eq) (add 490 (c252 s h eq) (add 508 (c792 s h eq) (add 676 (c1129 s h eq) (add 0 (c1526 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1710 : Cut (present s) (2^491 ||| 2^675) (2^688 ||| 2^592) := propagate (add 490 (c252 s h eq) (add 508 (c858 s h eq) (add 0 (c1582 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1711 : Cut (present s) (2^491 ||| 2^723) (2^688 ||| 2^592) := propagate (add 490 (c252 s h eq) (add 508 (c861 s h eq) (add 0 (c1583 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1712 : Cut (present s) (2^491 ||| 2^687) (2^688 ||| 2^592) := propagate (add 490 (c252 s h eq) (add 508 (c869 s h eq) (add 0 (c1584 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1713 : Cut (present s) (2^491 ||| 2^531) (2^688) := propagate (add 508 (c807 s h eq) (add 0 (c1579 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1714 : Cut (present s) (2^491 ||| 2^495) (2^688) := propagate (add 724 (c1577 s h eq) (add 490 (c252 s h eq) (add 593 (c964 s h eq) (add 508 (c805 s h eq) (add 0 (c1443 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1715 : Cut (present s) (2^491 ||| 2^833 ||| 2^1557) 0 := propagate (add 1558 (c1681 s h eq) (add 1655 (c299 s h eq) (add 1613 (c296 s h eq) (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1577 (c857 s h eq) (add 0 (c1512 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1716 : Cut (present s) (2^491 ||| 2^833) (2^1605 ||| 2^849) := propagate (add 1581 (c1682 s h eq) (add 1558 (c1681 s h eq) (add 1583 (c1683 s h eq) (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 916 (c1686 s h eq) (add 1557 (c1715 s h eq) (add 855 (c285 s h eq) (add 1653 (c1689 s h eq) (add 628 (c1094 s h eq) (add 1748 (c322 s h eq) (add 1033 (c314 s h eq) (add 1024 (c313 s h eq) (add 1021 (c312 s h eq) (add 1655 (c299 s h eq) (add 1613 (c296 s h eq) (add 1601 (c294 s h eq) (add 856 (c292 s h eq) (add 832 (c290 s h eq) (add 808 (c289 s h eq) (add 790 (c288 s h eq) (add 831 (c284 s h eq) (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1569 (c797 s h eq) (add 490 (c252 s h eq) (add 592 (c1696 s h eq) (add 688 (c1703 s h eq) (add 874 (c1694 s h eq) (add 507 (c1709 s h eq) (add 675 (c1710 s h eq) (add 723 (c1711 s h eq) (add 687 (c1712 s h eq) (add 531 (c1713 s h eq) (add 495 (c1714 s h eq) (add 636 (c1708 s h eq) (add 895 (c389 s h eq) (add 1664 (c419 s h eq) (add 1599 (c331 s h eq) (add 508 (c1611 s h eq) (add 801 (c783 s h eq) (add 892 (c810 s h eq) (add 850 (c983 s h eq) (add 1641 (c1531 s h eq) (add 1571 (c1502 s h eq) (add 802 (c339 s h eq) (add 1577 (c1005 s h eq) (add 1667 (c1011 s h eq) (add 826 (c875 s h eq) (add 1559 (c363 s h eq) (add 898 (c828 s h eq) (add 1790 (c1533 s h eq) (add 891 (c850 s h eq) (add 843 (c1528 s h eq) (add 940 (c311 s h eq) (add 844 (c303 s h eq) (add 0 (c1529 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1717 : Cut (present s) (2^1605) (2^628 ||| 2^490) := propagate (add 1558 (c1681 s h eq) (add 724 (c1577 s h eq) (add 592 (c1070 s h eq) (add 688 (c1290 s h eq) (add 676 (c1137 s h eq) (add 508 (c853 s h eq) (add 0 (c1526 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1718 : Cut (present s) (2^491 ||| 2^833) 0 := propagate (add 916 (c1686 s h eq) (add 1569 (c797 s h eq) (add 490 (c252 s h eq) (add 790 (c288 s h eq) (add 808 (c289 s h eq) (add 832 (c290 s h eq) (add 856 (c292 s h eq) (add 1021 (c312 s h eq) (add 1024 (c313 s h eq) (add 1033 (c314 s h eq) (add 628 (c1094 s h eq) (add 1605 (c1717 s h eq) (add 592 (c1696 s h eq) (add 849 (c1716 s h eq) (add 874 (c1694 s h eq) (add 802 (c701 s h eq) (add 844 (c704 s h eq) (add 826 (c835 s h eq) (add 850 (c836 s h eq) (add 892 (c839 s h eq) (add 895 (c840 s h eq) (add 898 (c841 s h eq) (add 940 (c842 s h eq) (add 0 (c1529 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1719 : Cut (present s) (2^491 ||| 2^849) (2^1605) := propagate (add 916 (c1686 s h eq) (add 490 (c252 s h eq) (add 1569 (c797 s h eq) (add 592 (c1696 s h eq) (add 874 (c1694 s h eq) (add 833 (c1718 s h eq) (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 851 (c794 s h eq) (add 1653 (c345 s h eq) (add 845 (c364 s h eq) (add 941 (c449 s h eq) (add 802 (c701 s h eq) (add 844 (c704 s h eq) (add 790 (c833 s h eq) (add 808 (c834 s h eq) (add 826 (c835 s h eq) (add 850 (c836 s h eq) (add 856 (c837 s h eq) (add 892 (c839 s h eq) (add 895 (c840 s h eq) (add 898 (c841 s h eq) (add 940 (c842 s h eq) (add 1021 (c843 s h eq) (add 1024 (c844 s h eq) (add 1033 (c845 s h eq) (add 1034 (c931 s h eq) (add 688 (c1270 s h eq) (add 832 (c1529 s h eq) (add 803 (c1530 s h eq) (add 831 (c372 s h eq) (add 508 (c784 s h eq) (add 0 (c1702 s h eq) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1720 : Cut (present s) (2^1653) (2^849) := propagate (add 1032 (c1685 s h eq) (add 939 (c1684 s h eq) (add 855 (c1161 s h eq) (add 0 (c1604 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1721 : Cut (present s) (2^491) (2^1605 ||| 2^1024 ||| 2^1021 ||| 2^898 ||| 2^895 ||| 2^826 ||| 2^688 ||| 2^508) := propagate (add 724 (c1577 s h eq) (add 1581 (c1682 s h eq) (add 1558 (c1681 s h eq) (add 1569 (c797 s h eq) (add 849 (c1719 s h eq) (add 1653 (c1720 s h eq) (add 591 (c1706 s h eq) (add 592 (c1696 s h eq) (add 833 (c1718 s h eq) (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 490 (c252 s h eq) (add 675 (c1710 s h eq) (add 723 (c1711 s h eq) (add 687 (c1712 s h eq) (add 531 (c1713 s h eq) (add 495 (c1714 s h eq) (add 636 (c1611 s h eq) (add 831 (c1702 s h eq) (add 628 (c1697 s h eq) (add 1599 (c367 s h eq) (add 627 (c384 s h eq) (add 941 (c447 s h eq) (add 1034 (c541 s h eq) (add 676 (c1526 s h eq) (add 507 (c1709 s h eq) (add 1577 (c1126 s h eq) (add 1613 (c1127 s h eq) (add 1641 (c1123 s h eq) (add 845 (c1700 s h eq) (add 1557 (c1531 s h eq) (add 1655 (c445 s h eq) (add 0 (c1512 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1722 : Cut (present s) (2^491 ||| 2^688) (2^1605) := propagate (add 1569 (c797 s h eq) (add 849 (c1719 s h eq) (add 1653 (c1720 s h eq) (add 591 (c1706 s h eq) (add 696 (c860 s h eq) (add 678 (c859 s h eq) (add 513 (c806 s h eq) (add 489 (c804 s h eq) (add 417 (c803 s h eq) (add 405 (c802 s h eq) (add 447 (c1269 s h eq) (add 495 (c1280 s h eq) (add 507 (c1281 s h eq) (add 627 (c1284 s h eq) (add 636 (c1285 s h eq) (add 639 (c1286 s h eq) (add 675 (c1287 s h eq) (add 687 (c1288 s h eq) (add 723 (c1574 s h eq) (add 531 (c1282 s h eq) (add 831 (c1703 s h eq) (add 459 (c1525 s h eq) (add 0 (c376 s h eq) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1723 : Cut (present s) (2^491 ||| 2^831) (2^1605 ||| 2^1024 ||| 2^1021 ||| 2^898 ||| 2^895 ||| 2^826) := propagate (add 1032 (c1685 s h eq) (add 916 (c1686 s h eq) (add 1558 (c1681 s h eq) (add 1581 (c1682 s h eq) (add 688 (c1722 s h eq) (add 508 (c1721 s h eq) (add 850 (c983 s h eq) (add 856 (c863 s h eq) (add 892 (c810 s h eq) (add 808 (c789 s h eq) (add 803 (c784 s h eq) (add 849 (c1719 s h eq) (add 1653 (c1720 s h eq) (add 490 (c252 s h eq) (add 1569 (c797 s h eq) (add 592 (c1696 s h eq) (add 874 (c1694 s h eq) (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 851 (c794 s h eq) (add 1599 (c367 s h eq) (add 790 (c370 s h eq) (add 832 (c372 s h eq) (add 1033 (c381 s h eq) (add 845 (c1357 s h eq) (add 940 (c378 s h eq) (add 844 (c1447 s h eq) (add 802 (c1529 s h eq) (add 1641 (c339 s h eq) (add 1557 (c855 s h eq) (add 0 (c1531 s h eq) (nil (present s))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1724 : Cut (present s) (2^491 ||| 2^1557) (2^1655 ||| 2^1613) := propagate (add 1558 (c1681 s h eq) (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1577 (c857 s h eq) (add 0 (c1512 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1725 : Cut (present s) (2^508 ||| 2^832 ||| 2^845 ||| 2^1599) (2^855 ||| 2^849 ||| 2^831) := propagate (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 801 (c783 s h eq) (add 891 (c871 s h eq) (add 843 (c395 s h eq) (add 0 (c1528 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1726 : Cut (present s) (2^845 ||| 2^940) (2^855 ||| 2^849 ||| 2^831 ||| 2^801) := propagate (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 891 (c438 s h eq) (add 843 (c400 s h eq) (add 0 (c1528 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1727 : Cut (present s) (2^491 ||| 2^845 ||| 2^1599) (2^1605 ||| 2^1024 ||| 2^1021 ||| 2^898 ||| 2^895 ||| 2^826) := propagate (add 1032 (c1685 s h eq) (add 916 (c1686 s h eq) (add 1558 (c1681 s h eq) (add 1583 (c1683 s h eq) (add 849 (c1719 s h eq) (add 688 (c1722 s h eq) (add 508 (c1721 s h eq) (add 801 (c783 s h eq) (add 831 (c1723 s h eq) (add 855 (c852 s h eq) (add 940 (c1726 s h eq) (add 844 (c1447 s h eq) (add 1655 (c445 s h eq) (add 1569 (c797 s h eq) (add 1613 (c1691 s h eq) (add 850 (c983 s h eq) (add 856 (c863 s h eq) (add 892 (c810 s h eq) (add 507 (c792 s h eq) (add 459 (c791 s h eq) (add 808 (c789 s h eq) (add 495 (c1714 s h eq) (add 531 (c1713 s h eq) (add 592 (c1696 s h eq) (add 687 (c1712 s h eq) (add 723 (c1711 s h eq) (add 675 (c1710 s h eq) (add 1653 (c1720 s h eq) (add 591 (c1706 s h eq) (add 490 (c252 s h eq) (add 874 (c1694 s h eq) (add 1649 (c943 s h eq) (add 696 (c860 s h eq) (add 678 (c859 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 513 (c806 s h eq) (add 489 (c804 s h eq) (add 417 (c803 s h eq) (add 405 (c802 s h eq) (add 1595 (c801 s h eq) (add 1033 (c325 s h eq) (add 1601 (c409 s h eq) (add 1748 (c413 s h eq) (add 1790 (c414 s h eq) (add 1577 (c866 s h eq) (add 1559 (c326 s h eq) (add 802 (c1453 s h eq) (add 832 (c1725 s h eq) (add 790 (c1529 s h eq) (add 627 (c416 s h eq) (add 1667 (c867 s h eq) (add 1571 (c864 s h eq) (add 447 (c868 s h eq) (add 1664 (c1533 s h eq) (add 636 (c419 s h eq) (add 639 (c420 s h eq) (add 0 (c1525 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1728 : Cut (present s) (2^491 ||| 2^845) (2^1605 ||| 2^1024 ||| 2^1021 ||| 2^898 ||| 2^895 ||| 2^826) := propagate (add 1558 (c1681 s h eq) (add 1581 (c1682 s h eq) (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 916 (c1686 s h eq) (add 1569 (c797 s h eq) (add 831 (c1723 s h eq) (add 1613 (c1691 s h eq) (add 688 (c1722 s h eq) (add 508 (c1721 s h eq) (add 850 (c983 s h eq) (add 856 (c863 s h eq) (add 892 (c810 s h eq) (add 808 (c789 s h eq) (add 801 (c783 s h eq) (add 849 (c1719 s h eq) (add 1653 (c1720 s h eq) (add 490 (c252 s h eq) (add 592 (c1696 s h eq) (add 874 (c1694 s h eq) (add 855 (c852 s h eq) (add 1655 (c445 s h eq) (add 844 (c1447 s h eq) (add 1557 (c1724 s h eq) (add 940 (c1726 s h eq) (add 1599 (c1727 s h eq) (add 1641 (c1531 s h eq) (add 790 (c338 s h eq) (add 802 (c339 s h eq) (add 891 (c870 s h eq) (add 843 (c1528 s h eq) (add 832 (c395 s h eq) (add 1033 (c403 s h eq) (add 0 (c1529 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1729 : Cut (present s) (2^491) (2^1605 ||| 2^1033 ||| 2^1024 ||| 2^1021 ||| 2^940 ||| 2^898 ||| 2^895 ||| 2^855 ||| 2^832 ||| 2^826 ||| 2^790) := propagate (add 1032 (c1685 s h eq) (add 939 (c1684 s h eq) (add 916 (c1686 s h eq) (add 845 (c1728 s h eq) (add 831 (c1723 s h eq) (add 688 (c1722 s h eq) (add 508 (c1721 s h eq) (add 850 (c983 s h eq) (add 856 (c863 s h eq) (add 892 (c810 s h eq) (add 808 (c789 s h eq) (add 803 (c784 s h eq) (add 849 (c1719 s h eq) (add 490 (c252 s h eq) (add 1569 (c797 s h eq) (add 592 (c1696 s h eq) (add 874 (c1694 s h eq) (add 833 (c1718 s h eq) (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 851 (c794 s h eq) (add 941 (c1699 s h eq) (add 1034 (c1620 s h eq) (add 0 (c1530 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1730 : Cut (present s) (2^491 ||| 2^855) (2^845 ||| 2^803) := propagate (add 833 (c1718 s h eq) (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 851 (c794 s h eq) (add 941 (c450 s h eq) (add 1034 (c932 s h eq) (add 0 (c1530 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1731 : Cut (present s) (2^491) (2^1605 ||| 2^1024 ||| 2^1021 ||| 2^898 ||| 2^895 ||| 2^826) := propagate (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 1558 (c1681 s h eq) (add 688 (c1722 s h eq) (add 849 (c1719 s h eq) (add 833 (c1718 s h eq) (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 851 (c794 s h eq) (add 508 (c1721 s h eq) (add 801 (c783 s h eq) (add 803 (c784 s h eq) (add 831 (c1723 s h eq) (add 845 (c1728 s h eq) (add 855 (c1730 s h eq) (add 941 (c1699 s h eq) (add 1034 (c1530 s h eq) (add 832 (c936 s h eq) (add 1033 (c953 s h eq) (add 891 (c1358 s h eq) (add 940 (c438 s h eq) (add 790 (c954 s h eq) (add 0 (c1729 s h eq) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1732 : Cut (present s) (2^491 ||| 2^826) (2^849 ||| 2^845) := propagate (add 833 (c1718 s h eq) (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 851 (c794 s h eq) (add 1034 (c935 s h eq) (add 803 (c1143 s h eq) (add 941 (c1530 s h eq) (add 831 (c1357 s h eq) (add 855 (c1730 s h eq) (add 0 (c1699 s h eq) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c1733 : Cut (present s) (2^491 ||| 2^1021) (2^1605 ||| 2^845) := propagate (add 724 (c1577 s h eq) (add 688 (c1722 s h eq) (add 495 (c1714 s h eq) (add 531 (c1713 s h eq) (add 1569 (c797 s h eq) (add 592 (c1696 s h eq) (add 687 (c1712 s h eq) (add 723 (c1711 s h eq) (add 675 (c1710 s h eq) (add 849 (c1719 s h eq) (add 1653 (c1720 s h eq) (add 591 (c1706 s h eq) (add 833 (c1718 s h eq) (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 851 (c794 s h eq) (add 490 (c252 s h eq) (add 831 (c379 s h eq) (add 941 (c921 s h eq) (add 1034 (c951 s h eq) (add 1613 (c1691 s h eq) (add 803 (c1530 s h eq) (add 507 (c486 s h eq) (add 1641 (c724 s h eq) (add 508 (c784 s h eq) (add 636 (c1611 s h eq) (add 628 (c1697 s h eq) (add 676 (c1526 s h eq) (add 1577 (c1126 s h eq) (add 627 (c1132 s h eq) (add 0 (c1700 s h eq) (nil (present s))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1734 : Cut (present s) (2^491 ||| 2^898) (2^845) := propagate (add 833 (c1718 s h eq) (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 851 (c794 s h eq) (add 941 (c919 s h eq) (add 1034 (c939 s h eq) (add 803 (c1146 s h eq) (add 0 (c1530 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1735 : Cut (present s) (2^491 ||| 2^1024) (2^1605 ||| 2^845) := propagate (add 724 (c1577 s h eq) (add 1569 (c797 s h eq) (add 592 (c1696 s h eq) (add 688 (c1722 s h eq) (add 687 (c1712 s h eq) (add 723 (c1711 s h eq) (add 675 (c1710 s h eq) (add 833 (c1718 s h eq) (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 851 (c794 s h eq) (add 490 (c252 s h eq) (add 941 (c922 s h eq) (add 1034 (c952 s h eq) (add 676 (c1147 s h eq) (add 803 (c1530 s h eq) (add 508 (c784 s h eq) (add 628 (c1697 s h eq) (add 0 (c1526 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1736 : Cut (present s) (2^491) (2^1605 ||| 2^845) := propagate (add 849 (c1719 s h eq) (add 833 (c1718 s h eq) (add 893 (c796 s h eq) (add 857 (c795 s h eq) (add 851 (c794 s h eq) (add 826 (c1732 s h eq) (add 1021 (c1733 s h eq) (add 898 (c1734 s h eq) (add 1024 (c1735 s h eq) (add 895 (c1731 s h eq) (add 941 (c918 s h eq) (add 1034 (c938 s h eq) (add 803 (c1145 s h eq) (add 0 (c1530 s h eq) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1737 : Cut (present s) (2^491 ||| 2^895) (2^1605) := propagate (add 724 (c1577 s h eq) (add 509 (c1538 s h eq) (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 845 (c1736 s h eq) (add 855 (c852 s h eq) (add 459 (c1422 s h eq) (add 688 (c1722 s h eq) (add 495 (c1714 s h eq) (add 531 (c1713 s h eq) (add 1569 (c797 s h eq) (add 592 (c1696 s h eq) (add 687 (c1712 s h eq) (add 723 (c1711 s h eq) (add 675 (c1710 s h eq) (add 849 (c1719 s h eq) (add 1653 (c1720 s h eq) (add 591 (c1706 s h eq) (add 696 (c860 s h eq) (add 678 (c859 s h eq) (add 513 (c806 s h eq) (add 489 (c804 s h eq) (add 417 (c803 s h eq) (add 405 (c802 s h eq) (add 447 (c388 s h eq) (add 636 (c389 s h eq) (add 639 (c390 s h eq) (add 891 (c435 s h eq) (add 508 (c1475 s h eq) (add 801 (c783 s h eq) (add 507 (c792 s h eq) (add 627 (c1640 s h eq) (add 0 (c1525 s h eq) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1738 : Cut (present s) (2^826 ||| 2^845) (2^891 ||| 2^855 ||| 2^849 ||| 2^801) := propagate (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 831 (c854 s h eq) (add 843 (c862 s h eq) (add 0 (c1528 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1739 : Cut (present s) (2^845 ||| 2^1021) (2^891 ||| 2^855 ||| 2^849 ||| 2^801) := propagate (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 831 (c379 s h eq) (add 843 (c401 s h eq) (add 0 (c1528 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1740 : Cut (present s) (2^491 ||| 2^898) (2^1605 ||| 2^891 ||| 2^801) := propagate (add 1558 (c1681 s h eq) (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 1581 (c1682 s h eq) (add 845 (c1736 s h eq) (add 855 (c852 s h eq) (add 849 (c1719 s h eq) (add 1653 (c1720 s h eq) (add 1569 (c797 s h eq) (add 843 (c399 s h eq) (add 1641 (c828 s h eq) (add 1557 (c856 s h eq) (add 831 (c1528 s h eq) (add 1599 (c1531 s h eq) (add 0 (c367 s h eq) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1741 : Cut (present s) (2^491) (2^1605 ||| 2^891 ||| 2^801) := propagate (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 895 (c1737 s h eq) (add 845 (c1736 s h eq) (add 855 (c852 s h eq) (add 849 (c1719 s h eq) (add 826 (c1738 s h eq) (add 1021 (c1739 s h eq) (add 898 (c1740 s h eq) (add 1024 (c1731 s h eq) (add 831 (c380 s h eq) (add 843 (c402 s h eq) (add 0 (c1528 s h eq) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1742 : Cut (present s) (2^491 ||| 2^891 ||| 2^1024) (2^1605) := propagate (add 724 (c1577 s h eq) (add 1581 (c1682 s h eq) (add 1558 (c1681 s h eq) (add 1583 (c1683 s h eq) (add 845 (c1736 s h eq) (add 1655 (c445 s h eq) (add 1613 (c355 s h eq) (add 1557 (c1724 s h eq) (add 628 (c1096 s h eq) (add 1571 (c353 s h eq) (add 688 (c1722 s h eq) (add 849 (c1719 s h eq) (add 1653 (c1720 s h eq) (add 1569 (c797 s h eq) (add 592 (c1696 s h eq) (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 490 (c252 s h eq) (add 676 (c1147 s h eq) (add 508 (c1526 s h eq) (add 1641 (c877 s h eq) (add 1577 (c847 s h eq) (add 1664 (c848 s h eq) (add 1667 (c849 s h eq) (add 1790 (c850 s h eq) (add 1599 (c1531 s h eq) (add 1601 (c409 s h eq) (add 1748 (c413 s h eq) (add 1559 (c326 s h eq) (add 0 (c1533 s h eq) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1743 : Cut (present s) (2^491 ||| 2^891 ||| 2^1599) (2^1605) := propagate (add 1558 (c1681 s h eq) (add 724 (c1577 s h eq) (add 509 (c1538 s h eq) (add 1583 (c1683 s h eq) (add 895 (c1737 s h eq) (add 826 (c352 s h eq) (add 898 (c436 s h eq) (add 1024 (c1742 s h eq) (add 1021 (c1731 s h eq) (add 1613 (c355 s h eq) (add 1571 (c353 s h eq) (add 845 (c1736 s h eq) (add 1655 (c445 s h eq) (add 688 (c1722 s h eq) (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1601 (c409 s h eq) (add 1748 (c413 s h eq) (add 1790 (c414 s h eq) (add 1577 (c866 s h eq) (add 1559 (c326 s h eq) (add 447 (c570 s h eq) (add 508 (c1475 s h eq) (add 1664 (c848 s h eq) (add 1667 (c849 s h eq) (add 0 (c1533 s h eq) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1744 : Cut (present s) (2^491 ||| 2^891) (2^1605) := propagate (add 1558 (c1681 s h eq) (add 1581 (c1682 s h eq) (add 724 (c1577 s h eq) (add 895 (c1737 s h eq) (add 845 (c1736 s h eq) (add 1655 (c445 s h eq) (add 688 (c1722 s h eq) (add 849 (c1719 s h eq) (add 1653 (c1720 s h eq) (add 1569 (c797 s h eq) (add 592 (c1696 s h eq) (add 490 (c252 s h eq) (add 826 (c352 s h eq) (add 1613 (c355 s h eq) (add 898 (c436 s h eq) (add 628 (c1096 s h eq) (add 1557 (c1724 s h eq) (add 1024 (c1742 s h eq) (add 1021 (c1731 s h eq) (add 1599 (c1743 s h eq) (add 1641 (c1531 s h eq) (add 676 (c1123 s h eq) (add 508 (c876 s h eq) (add 0 (c1526 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1745 : Cut (present s) (2^491) (2^1605) := propagate (add 1558 (c1681 s h eq) (add 1581 (c1682 s h eq) (add 1583 (c1683 s h eq) (add 1649 (c943 s h eq) (add 1661 (c816 s h eq) (add 1643 (c815 s h eq) (add 1607 (c814 s h eq) (add 1595 (c801 s h eq) (add 1569 (c797 s h eq) (add 849 (c1719 s h eq) (add 1653 (c1720 s h eq) (add 845 (c1736 s h eq) (add 1655 (c445 s h eq) (add 891 (c1744 s h eq) (add 801 (c1741 s h eq) (add 1641 (c527 s h eq) (add 1571 (c533 s h eq) (add 1577 (c534 s h eq) (add 1664 (c538 s h eq) (add 1613 (c766 s h eq) (add 1667 (c1140 s h eq) (add 1557 (c1138 s h eq) (add 1559 (c1139 s h eq) (add 1599 (c1531 s h eq) (add 1601 (c409 s h eq) (add 1748 (c413 s h eq) (add 1790 (c414 s h eq) (add 0 (c1533 s h eq) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1746 : Cut (present s) (2^491) 0 := propagate (add 1558 (c1681 s h eq) (add 490 (c252 s h eq) (add 1605 (c1745 s h eq) (add 592 (c1070 s h eq) (add 688 (c1290 s h eq) (add 508 (c853 s h eq) (add 628 (c1717 s h eq) (add 675 (c1710 s h eq) (add 723 (c1711 s h eq) (add 687 (c1712 s h eq) (add 0 (c1697 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1747 : Cut (present s) (2^1605) 0 := propagate (add 1558 (c1681 s h eq) (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 593 (c456 s h eq) (add 688 (c1290 s h eq) (add 677 (c494 s h eq) (add 508 (c853 s h eq) (add 725 (c1527 s h eq) (add 0 (c1586 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c1748 : Cut (present s) (2^843 ||| 2^845 ||| 2^1599) (2^1021 ||| 2^940 ||| 2^895 ||| 2^826 ||| 2^802 ||| 2^790) := propagate (add 916 (c1686 s h eq) (add 850 (c304 s h eq) (add 1033 (c325 s h eq) (add 808 (c324 s h eq) (add 874 (c1692 s h eq) (add 856 (c397 s h eq) (add 892 (c1164 s h eq) (add 844 (c396 s h eq) (add 832 (c395 s h eq) (add 1024 (c402 s h eq) (add 898 (c399 s h eq) (add 0 (c1529 s h eq) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1749 : Cut (present s) (2^843 ||| 2^1599) 202240477672010539619546861845332316492931218335336688744844810327974196714552645802528095555727044056453786158372302925205298655356420782527238060462355545065402849910424344279740944834449812943777528247258673945818720745492637387052351178538093615179991154850989445711113217024321913316919940012043770265600 := propagate (add 1032 (c1685 s h eq) (add 939 (c1684 s h eq) (add 916 (c1686 s h eq) (add 845 (c1748 s h eq) (add 850 (c304 s h eq) (add 831 (c367 s h eq) (add 849 (c344 s h eq) (add 1033 (c325 s h eq) (add 808 (c324 s h eq) (add 844 (c1529 s h eq) (add 1034 (c1620 s h eq) (add 833 (c303 s h eq) (add 0 (c1530 s h eq) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1750 : Cut (present s) (2^677 ||| 2^892) (2^688) := propagate (add 724 (c1577 s h eq) (add 490 (c305 s h eq) (add 508 (c810 s h eq) (add 0 (c1472 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1751 : Cut (present s) (2^677 ||| 2^856) (2^688) := propagate (add 724 (c1577 s h eq) (add 508 (c863 s h eq) (add 490 (c500 s h eq) (add 0 (c1472 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1752 : Cut (present s) (2^874) (2^592) := propagate (add 490 (c1695 s h eq) (add 0 (c1694 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1753 : Cut (present s) (2^857) (2^593) := propagate (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 677 (c492 s h eq) (add 725 (c1033 s h eq) (add 0 (c1527 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1754 : Cut (present s) (2^843 ||| 2^1599) (2^1024 ||| 2^1021 ||| 2^898 ||| 2^895 ||| 2^892 ||| 2^874 ||| 2^856 ||| 2^855 ||| 2^832 ||| 2^826 ||| 2^802 ||| 2^790) := propagate (add 1558 (c1681 s h eq) (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 916 (c1686 s h eq) (add 849 (c344 s h eq) (add 808 (c324 s h eq) (add 850 (c304 s h eq) (add 940 (c569 s h eq) (add 1033 (c325 s h eq) (add 831 (c367 s h eq) (add 893 (c1622 s h eq) (add 851 (c488 s h eq) (add 941 (c1699 s h eq) (add 593 (c455 s h eq) (add 857 (c1753 s h eq) (add 844 (c1529 s h eq) (add 803 (c1749 s h eq) (add 0 (c650 s h eq) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1755 : Cut (present s) (2^843 ||| 2^1599) (2^1024 ||| 2^1021 ||| 2^898 ||| 2^895 ||| 2^892 ||| 2^874 ||| 2^856 ||| 2^855 ||| 2^832 ||| 2^826 ||| 2^790 ||| 2^591) := propagate (add 1558 (c1681 s h eq) (add 1032 (c1685 s h eq) (add 939 (c1684 s h eq) (add 916 (c1686 s h eq) (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 724 (c1577 s h eq) (add 940 (c569 s h eq) (add 851 (c488 s h eq) (add 495 (c306 s h eq) (add 850 (c304 s h eq) (add 831 (c367 s h eq) (add 849 (c344 s h eq) (add 941 (c1699 s h eq) (add 593 (c455 s h eq) (add 857 (c1753 s h eq) (add 723 (c337 s h eq) (add 531 (c329 s h eq) (add 405 (c327 s h eq) (add 1033 (c325 s h eq) (add 808 (c324 s h eq) (add 1034 (c1620 s h eq) (add 893 (c1622 s h eq) (add 802 (c1754 s h eq) (add 803 (c572 s h eq) (add 417 (c819 s h eq) (add 725 (c1039 s h eq) (add 688 (c1264 s h eq) (add 845 (c393 s h eq) (add 833 (c1530 s h eq) (add 677 (c1527 s h eq) (add 627 (c300 s h eq) (add 636 (c331 s h eq) (add 447 (c328 s h eq) (add 639 (c332 s h eq) (add 459 (c594 s h eq) (add 675 (c514 s h eq) (add 678 (c515 s h eq) (add 687 (c516 s h eq) (add 696 (c517 s h eq) (add 490 (c1419 s h eq) (add 508 (c1472 s h eq) (add 507 (c792 s h eq) (add 513 (c793 s h eq) (add 489 (c984 s h eq) (add 0 (c1525 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1756 : Cut (present s) (2^892) (2^593) := propagate (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 725 (c1061 s h eq) (add 677 (c1527 s h eq) (add 688 (c1258 s h eq) (add 0 (c1750 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1757 : Cut (present s) (2^856) (2^593) := propagate (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 508 (c863 s h eq) (add 688 (c1278 s h eq) (add 677 (c1751 s h eq) (add 725 (c1586 s h eq) (add 0 (c1527 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1758 : Cut (present s) (2^725) (2^1034 ||| 2^941 ||| 2^857 ||| 2^851 ||| 2^845 ||| 2^833) := propagate (add 803 (c1031 s h eq) (add 893 (c1034 s h eq) (add 0 (c1530 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1759 : Cut (present s) (2^832 ||| 2^843 ||| 2^1599) (2^941 ||| 2^591) := propagate (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 724 (c1577 s h eq) (add 851 (c488 s h eq) (add 495 (c306 s h eq) (add 593 (c455 s h eq) (add 857 (c1753 s h eq) (add 531 (c329 s h eq) (add 833 (c290 s h eq) (add 1034 (c936 s h eq) (add 845 (c395 s h eq) (add 447 (c535 s h eq) (add 639 (c640 s h eq) (add 459 (c1590 s h eq) (add 725 (c1758 s h eq) (add 677 (c1527 s h eq) (add 627 (c512 s h eq) (add 636 (c513 s h eq) (add 687 (c516 s h eq) (add 688 (c1258 s h eq) (add 490 (c1419 s h eq) (add 508 (c1472 s h eq) (add 803 (c784 s h eq) (add 893 (c979 s h eq) (add 0 (c1530 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1760 : Cut (present s) (2^508 ||| 2^1599) (2^696 ||| 2^677 ||| 2^675 ||| 2^627 ||| 2^591 ||| 2^495) := propagate (add 491 (c1746 s h eq) (add 509 (c1538 s h eq) (add 593 (c455 s h eq) (add 725 (c1527 s h eq) (add 639 (c1054 s h eq) (add 636 (c1053 s h eq) (add 513 (c1049 s h eq) (add 459 (c1046 s h eq) (add 447 (c1045 s h eq) (add 678 (c1561 s h eq) (add 489 (c1560 s h eq) (add 723 (c337 s h eq) (add 531 (c329 s h eq) (add 405 (c327 s h eq) (add 417 (c790 s h eq) (add 507 (c792 s h eq) (add 687 (c1562 s h eq) (add 0 (c1525 s h eq) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1761 : Cut (present s) (2^1599) (2^1024 ||| 2^1021 ||| 2^898 ||| 2^895 ||| 2^891 ||| 2^874 ||| 2^855 ||| 2^826 ||| 2^801 ||| 2^591) := propagate (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 593 (c455 s h eq) (add 856 (c1757 s h eq) (add 892 (c1756 s h eq) (add 857 (c1753 s h eq) (add 831 (c367 s h eq) (add 849 (c344 s h eq) (add 723 (c337 s h eq) (add 531 (c329 s h eq) (add 405 (c327 s h eq) (add 941 (c1699 s h eq) (add 843 (c1528 s h eq) (add 495 (c306 s h eq) (add 851 (c488 s h eq) (add 832 (c1759 s h eq) (add 790 (c1755 s h eq) (add 833 (c288 s h eq) (add 627 (c416 s h eq) (add 675 (c421 s h eq) (add 696 (c422 s h eq) (add 677 (c496 s h eq) (add 803 (c1142 s h eq) (add 725 (c1527 s h eq) (add 489 (c1560 s h eq) (add 678 (c1561 s h eq) (add 893 (c1034 s h eq) (add 447 (c1045 s h eq) (add 459 (c1046 s h eq) (add 513 (c1049 s h eq) (add 636 (c1053 s h eq) (add 639 (c1054 s h eq) (add 508 (c1760 s h eq) (add 688 (c1586 s h eq) (add 1034 (c1272 s h eq) (add 507 (c1281 s h eq) (add 687 (c1288 s h eq) (add 845 (c1530 s h eq) (add 417 (c1525 s h eq) (add 0 (c1300 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1762 : Cut (present s) (2^855) (2^593) := propagate (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 724 (c1577 s h eq) (add 857 (c1753 s h eq) (add 833 (c285 s h eq) (add 941 (c450 s h eq) (add 725 (c1029 s h eq) (add 677 (c1527 s h eq) (add 851 (c491 s h eq) (add 688 (c1258 s h eq) (add 845 (c997 s h eq) (add 1034 (c1022 s h eq) (add 490 (c490 s h eq) (add 508 (c1472 s h eq) (add 803 (c784 s h eq) (add 893 (c979 s h eq) (add 0 (c1530 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1763 : Cut (present s) (2^826 ||| 2^843) (2^941 ||| 2^857) := propagate (add 851 (c488 s h eq) (add 893 (c550 s h eq) (add 1034 (c935 s h eq) (add 803 (c1143 s h eq) (add 833 (c808 s h eq) (add 845 (c862 s h eq) (add 0 (c1530 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1764 : Cut (present s) (2^833 ||| 2^1599) (2^677 ||| 2^639 ||| 2^591 ||| 2^495 ||| 2^459 ||| 2^447) := propagate (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 636 (c331 s h eq) (add 627 (c300 s h eq) (add 593 (c455 s h eq) (add 723 (c337 s h eq) (add 531 (c329 s h eq) (add 405 (c327 s h eq) (add 725 (c1527 s h eq) (add 489 (c1560 s h eq) (add 678 (c1561 s h eq) (add 513 (c1049 s h eq) (add 675 (c1055 s h eq) (add 696 (c1058 s h eq) (add 508 (c1760 s h eq) (add 688 (c1586 s h eq) (add 507 (c1281 s h eq) (add 687 (c1288 s h eq) (add 417 (c1573 s h eq) (add 0 (c1525 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1765 : Cut (present s) (2^843 ||| 2^898 ||| 2^1599) (2^591) := propagate (add 724 (c1577 s h eq) (add 851 (c488 s h eq) (add 495 (c306 s h eq) (add 831 (c367 s h eq) (add 849 (c344 s h eq) (add 593 (c455 s h eq) (add 855 (c1762 s h eq) (add 941 (c1699 s h eq) (add 857 (c1753 s h eq) (add 723 (c337 s h eq) (add 531 (c329 s h eq) (add 405 (c327 s h eq) (add 893 (c554 s h eq) (add 1034 (c939 s h eq) (add 803 (c1146 s h eq) (add 845 (c399 s h eq) (add 639 (c647 s h eq) (add 447 (c568 s h eq) (add 833 (c1530 s h eq) (add 627 (c300 s h eq) (add 636 (c331 s h eq) (add 459 (c594 s h eq) (add 677 (c1764 s h eq) (add 675 (c514 s h eq) (add 678 (c515 s h eq) (add 687 (c516 s h eq) (add 696 (c517 s h eq) (add 688 (c1258 s h eq) (add 490 (c1419 s h eq) (add 508 (c1472 s h eq) (add 417 (c790 s h eq) (add 507 (c792 s h eq) (add 513 (c793 s h eq) (add 489 (c984 s h eq) (add 0 (c1525 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1766 : Cut (present s) (2^843 ||| 2^895 ||| 2^1599) (2^591) := propagate (add 724 (c1577 s h eq) (add 851 (c488 s h eq) (add 495 (c306 s h eq) (add 831 (c367 s h eq) (add 849 (c344 s h eq) (add 593 (c455 s h eq) (add 855 (c1762 s h eq) (add 941 (c1699 s h eq) (add 857 (c1753 s h eq) (add 723 (c337 s h eq) (add 531 (c329 s h eq) (add 405 (c327 s h eq) (add 417 (c387 s h eq) (add 447 (c388 s h eq) (add 636 (c389 s h eq) (add 639 (c390 s h eq) (add 893 (c553 s h eq) (add 1034 (c938 s h eq) (add 803 (c1145 s h eq) (add 845 (c398 s h eq) (add 833 (c1530 s h eq) (add 627 (c300 s h eq) (add 459 (c594 s h eq) (add 677 (c1764 s h eq) (add 675 (c514 s h eq) (add 678 (c515 s h eq) (add 687 (c516 s h eq) (add 696 (c517 s h eq) (add 688 (c1258 s h eq) (add 490 (c1419 s h eq) (add 508 (c1472 s h eq) (add 507 (c792 s h eq) (add 513 (c793 s h eq) (add 489 (c984 s h eq) (add 0 (c1525 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1767 : Cut (present s) (2^843 ||| 2^1024 ||| 2^1599) (2^591) := propagate (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 724 (c1577 s h eq) (add 851 (c488 s h eq) (add 495 (c306 s h eq) (add 831 (c367 s h eq) (add 849 (c344 s h eq) (add 593 (c455 s h eq) (add 855 (c1762 s h eq) (add 941 (c1699 s h eq) (add 857 (c1753 s h eq) (add 531 (c329 s h eq) (add 833 (c313 s h eq) (add 639 (c649 s h eq) (add 1034 (c952 s h eq) (add 845 (c402 s h eq) (add 447 (c571 s h eq) (add 725 (c1758 s h eq) (add 459 (c1590 s h eq) (add 677 (c1527 s h eq) (add 627 (c512 s h eq) (add 636 (c513 s h eq) (add 687 (c516 s h eq) (add 688 (c1258 s h eq) (add 490 (c1419 s h eq) (add 508 (c1472 s h eq) (add 803 (c784 s h eq) (add 893 (c979 s h eq) (add 0 (c1530 s h eq) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1768 : Cut (present s) (2^1599) (2^891 ||| 2^874 ||| 2^801 ||| 2^591) := propagate (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 724 (c1577 s h eq) (add 531 (c329 s h eq) (add 849 (c344 s h eq) (add 831 (c367 s h eq) (add 593 (c455 s h eq) (add 857 (c1753 s h eq) (add 855 (c1762 s h eq) (add 941 (c1699 s h eq) (add 843 (c1528 s h eq) (add 495 (c306 s h eq) (add 851 (c488 s h eq) (add 826 (c1763 s h eq) (add 898 (c1765 s h eq) (add 895 (c1766 s h eq) (add 1024 (c1767 s h eq) (add 1021 (c1761 s h eq) (add 833 (c312 s h eq) (add 1034 (c951 s h eq) (add 845 (c401 s h eq) (add 639 (c648 s h eq) (add 447 (c570 s h eq) (add 725 (c1758 s h eq) (add 459 (c1590 s h eq) (add 677 (c1527 s h eq) (add 627 (c512 s h eq) (add 636 (c513 s h eq) (add 687 (c516 s h eq) (add 688 (c1258 s h eq) (add 490 (c1419 s h eq) (add 508 (c1472 s h eq) (add 803 (c784 s h eq) (add 893 (c979 s h eq) (add 0 (c1530 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1769 : Cut (present s) (2^1034 ||| 2^1557) (2^831 ||| 2^592) := propagate (add 491 (c1746 s h eq) (add 1558 (c1681 s h eq) (add 1032 (c1685 s h eq) (add 939 (c1684 s h eq) (add 916 (c1686 s h eq) (add 724 (c1577 s h eq) (add 593 (c454 s h eq) (add 855 (c1762 s h eq) (add 856 (c1757 s h eq) (add 892 (c1756 s h eq) (add 676 (c1548 s h eq) (add 940 (c548 s h eq) (add 790 (c405 s h eq) (add 874 (c1752 s h eq) (add 849 (c931 s h eq) (add 826 (c935 s h eq) (add 832 (c936 s h eq) (add 850 (c937 s h eq) (add 895 (c938 s h eq) (add 898 (c939 s h eq) (add 1021 (c951 s h eq) (add 1024 (c952 s h eq) (add 1033 (c953 s h eq) (add 628 (c1100 s h eq) (add 688 (c1272 s h eq) (add 490 (c546 s h eq) (add 808 (c1620 s h eq) (add 508 (c1526 s h eq) (add 0 (c789 s h eq) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1770 : Cut (present s) (2^1557) (2^1569 ||| 2^893 ||| 2^891 ||| 2^851 ||| 2^845 ||| 2^803 ||| 2^801 ||| 2^591) := propagate (add 1605 (c1747 s h eq) (add 1583 (c1683 s h eq) (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 724 (c1577 s h eq) (add 1558 (c1681 s h eq) (add 916 (c1686 s h eq) (add 22 (c1687 s h eq) (add 148 (c1688 s h eq) (add 593 (c454 s h eq) (add 855 (c1762 s h eq) (add 856 (c1757 s h eq) (add 892 (c1756 s h eq) (add 857 (c1753 s h eq) (add 1571 (c316 s h eq) (add 1667 (c565 s h eq) (add 1559 (c315 s h eq) (add 211 (c627 s h eq) (add 46 (c603 s h eq) (add 19 (c597 s h eq) (add 1664 (c1163 s h eq) (add 1601 (c382 s h eq) (add 1748 (c442 s h eq) (add 1790 (c443 s h eq) (add 940 (c548 s h eq) (add 1655 (c441 s h eq) (add 1595 (c440 s h eq) (add 1607 (c318 s h eq) (add 790 (c405 s h eq) (add 941 (c545 s h eq) (add 1577 (c857 s h eq) (add 1643 (c561 s h eq) (add 531 (c319 s h eq) (add 592 (c1696 s h eq) (add 874 (c1752 s h eq) (add 831 (c1357 s h eq) (add 1613 (c1691 s h eq) (add 1034 (c1769 s h eq) (add 833 (c1530 s h eq) (add 808 (c289 s h eq) (add 832 (c290 s h eq) (add 1649 (c298 s h eq) (add 627 (c300 s h eq) (add 1021 (c312 s h eq) (add 1024 (c313 s h eq) (add 1033 (c314 s h eq) (add 28 (c599 s h eq) (add 76 (c610 s h eq) (add 447 (c579 s h eq) (add 1661 (c1533 s h eq) (add 10 (c595 s h eq) (add 16 (c596 s h eq) (add 52 (c604 s h eq) (add 82 (c611 s h eq) (add 205 (c626 s h eq) (add 253 (c630 s h eq) (add 256 (c631 s h eq) (add 725 (c1299 s h eq) (add 677 (c1527 s h eq) (add 849 (c489 s h eq) (add 826 (c498 s h eq) (add 636 (c513 s h eq) (add 687 (c516 s h eq) (add 688 (c1258 s h eq) (add 508 (c1024 s h eq) (add 843 (c1528 s h eq) (add 495 (c1612 s h eq) (add 490 (c1472 s h eq) (add 850 (c304 s h eq) (add 844 (c303 s h eq) (add 70 (c608 s h eq) (add 103 (c614 s h eq) (add 106 (c615 s h eq) (add 112 (c616 s h eq) (add 124 (c620 s h eq) (add 301 (c635 s h eq) (add 802 (c307 s h eq) (add 898 (c309 s h eq) (add 895 (c1529 s h eq) (add 639 (c390 s h eq) (add 31 (c600 s h eq) (add 34 (c601 s h eq) (add 40 (c602 s h eq) (add 58 (c605 s h eq) (add 88 (c612 s h eq) (add 115 (c617 s h eq) (add 118 (c618 s h eq) (add 121 (c619 s h eq) (add 127 (c621 s h eq) (add 199 (c625 s h eq) (add 217 (c628 s h eq) (add 265 (c632 s h eq) (add 289 (c633 s h eq) (add 304 (c636 s h eq) (add 307 (c637 s h eq) (add 340 (c639 s h eq) (add 313 (c638 s h eq) (add 130 (c622 s h eq) (add 295 (c634 s h eq) (add 459 (c1419 s h eq) (add 100 (c613 s h eq) (add 73 (c609 s h eq) (add 172 (c624 s h eq) (add 64 (c607 s h eq) (add 61 (c606 s h eq) (add 241 (c629 s h eq) (add 0 (c1534 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1771 : Cut (present s) (2^843 ||| 2^845 ||| 2^1557) (2^1024 ||| 2^1021 ||| 2^898 ||| 2^895 ||| 2^874 ||| 2^826) := propagate (add 1558 (c1681 s h eq) (add 916 (c1686 s h eq) (add 850 (c374 s h eq) (add 593 (c454 s h eq) (add 856 (c1757 s h eq) (add 892 (c1756 s h eq) (add 940 (c548 s h eq) (add 790 (c405 s h eq) (add 808 (c394 s h eq) (add 1033 (c403 s h eq) (add 844 (c396 s h eq) (add 832 (c395 s h eq) (add 802 (c393 s h eq) (add 0 (c1529 s h eq) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1772 : Cut (present s) (2^845 ||| 2^1557) (2^1024 ||| 2^898 ||| 2^895 ||| 2^891 ||| 2^874 ||| 2^801) := propagate (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 1558 (c1681 s h eq) (add 916 (c1686 s h eq) (add 491 (c1746 s h eq) (add 724 (c1577 s h eq) (add 509 (c1538 s h eq) (add 1583 (c1683 s h eq) (add 849 (c364 s h eq) (add 593 (c454 s h eq) (add 855 (c1762 s h eq) (add 1021 (c1739 s h eq) (add 826 (c1738 s h eq) (add 1649 (c385 s h eq) (add 850 (c374 s h eq) (add 856 (c1757 s h eq) (add 892 (c1756 s h eq) (add 1571 (c316 s h eq) (add 1667 (c565 s h eq) (add 1559 (c315 s h eq) (add 1664 (c1163 s h eq) (add 1601 (c382 s h eq) (add 1748 (c442 s h eq) (add 1790 (c443 s h eq) (add 940 (c548 s h eq) (add 1655 (c441 s h eq) (add 1595 (c440 s h eq) (add 1607 (c318 s h eq) (add 790 (c405 s h eq) (add 1577 (c857 s h eq) (add 1643 (c561 s h eq) (add 843 (c1771 s h eq) (add 844 (c1412 s h eq) (add 831 (c1528 s h eq) (add 808 (c371 s h eq) (add 832 (c372 s h eq) (add 1033 (c381 s h eq) (add 447 (c542 s h eq) (add 802 (c1529 s h eq) (add 725 (c1039 s h eq) (add 688 (c1264 s h eq) (add 677 (c1527 s h eq) (add 508 (c1475 s h eq) (add 1613 (c505 s h eq) (add 1661 (c1024 s h eq) (add 0 (c1533 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1773 : Cut (present s) (2^508 ||| 2^677 ||| 2^1557) (2^1649) := propagate (add 1558 (c1681 s h eq) (add 1583 (c1683 s h eq) (add 1571 (c316 s h eq) (add 1667 (c565 s h eq) (add 1559 (c315 s h eq) (add 1664 (c1163 s h eq) (add 1601 (c382 s h eq) (add 1748 (c442 s h eq) (add 1790 (c443 s h eq) (add 1655 (c441 s h eq) (add 1595 (c440 s h eq) (add 1607 (c318 s h eq) (add 1577 (c857 s h eq) (add 1643 (c561 s h eq) (add 1613 (c505 s h eq) (add 1661 (c1024 s h eq) (add 0 (c1533 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1774 : Cut (present s) (2^508 ||| 2^1557) (2^1649 ||| 2^687 ||| 2^639 ||| 2^636 ||| 2^627 ||| 2^591 ||| 2^495 ||| 2^459 ||| 2^447 ||| 2^417) := propagate (add 1558 (c1681 s h eq) (add 405 (c991 s h eq) (add 593 (c454 s h eq) (add 531 (c319 s h eq) (add 507 (c792 s h eq) (add 513 (c793 s h eq) (add 696 (c973 s h eq) (add 677 (c1773 s h eq) (add 489 (c1560 s h eq) (add 678 (c1561 s h eq) (add 675 (c1557 s h eq) (add 723 (c1558 s h eq) (add 0 (c1525 s h eq) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1775 : Cut (present s) (2^845 ||| 2^895 ||| 2^1557) (2^891 ||| 2^801 ||| 2^591) := propagate (add 1558 (c1681 s h eq) (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 724 (c1577 s h eq) (add 509 (c1538 s h eq) (add 593 (c454 s h eq) (add 855 (c1762 s h eq) (add 459 (c1422 s h eq) (add 627 (c1640 s h eq) (add 1649 (c385 s h eq) (add 849 (c364 s h eq) (add 405 (c991 s h eq) (add 531 (c319 s h eq) (add 417 (c387 s h eq) (add 447 (c388 s h eq) (add 636 (c389 s h eq) (add 639 (c390 s h eq) (add 843 (c398 s h eq) (add 831 (c1528 s h eq) (add 495 (c377 s h eq) (add 687 (c391 s h eq) (add 508 (c1774 s h eq) (add 688 (c1475 s h eq) (add 677 (c1258 s h eq) (add 507 (c1281 s h eq) (add 675 (c1287 s h eq) (add 696 (c1572 s h eq) (add 723 (c1574 s h eq) (add 513 (c1575 s h eq) (add 489 (c1560 s h eq) (add 678 (c1561 s h eq) (add 0 (c1525 s h eq) (nil (present s)))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1776 : Cut (present s) (2^845 ||| 2^1024) (2^891 ||| 2^855 ||| 2^801) := propagate (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 849 (c364 s h eq) (add 831 (c380 s h eq) (add 843 (c402 s h eq) (add 0 (c1528 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c1777 : Cut (present s) (2^688 ||| 2^1557) (2^687 ||| 2^627 ||| 2^591 ||| 2^495 ||| 2^459 ||| 2^447) := propagate (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 1558 (c1681 s h eq) (add 405 (c991 s h eq) (add 593 (c454 s h eq) (add 531 (c319 s h eq) (add 677 (c1258 s h eq) (add 507 (c1281 s h eq) (add 636 (c1285 s h eq) (add 639 (c1286 s h eq) (add 675 (c1287 s h eq) (add 696 (c1572 s h eq) (add 723 (c1574 s h eq) (add 513 (c1575 s h eq) (add 725 (c1527 s h eq) (add 489 (c1560 s h eq) (add 678 (c1561 s h eq) (add 417 (c1295 s h eq) (add 0 (c1525 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1778 : Cut (present s) (2^845 ||| 2^1557) (2^891 ||| 2^874 ||| 2^801 ||| 2^591) := propagate (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 1558 (c1681 s h eq) (add 724 (c1577 s h eq) (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 593 (c454 s h eq) (add 855 (c1762 s h eq) (add 405 (c991 s h eq) (add 531 (c319 s h eq) (add 849 (c364 s h eq) (add 1649 (c385 s h eq) (add 627 (c1640 s h eq) (add 459 (c1422 s h eq) (add 895 (c1775 s h eq) (add 1024 (c1776 s h eq) (add 898 (c1772 s h eq) (add 843 (c399 s h eq) (add 831 (c1528 s h eq) (add 495 (c377 s h eq) (add 687 (c391 s h eq) (add 447 (c542 s h eq) (add 688 (c1777 s h eq) (add 508 (c1475 s h eq) (add 417 (c790 s h eq) (add 507 (c792 s h eq) (add 513 (c793 s h eq) (add 696 (c973 s h eq) (add 677 (c1773 s h eq) (add 725 (c1527 s h eq) (add 489 (c1560 s h eq) (add 678 (c1561 s h eq) (add 675 (c1557 s h eq) (add 723 (c1558 s h eq) (add 636 (c1053 s h eq) (add 639 (c1054 s h eq) (add 0 (c1525 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1779 : Cut (present s) (2^851) (2^593) := propagate (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 677 (c491 s h eq) (add 725 (c1032 s h eq) (add 0 (c1527 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1780 : Cut (present s) (2^893 ||| 2^1557) (2^591) := propagate (add 1558 (c1681 s h eq) (add 1583 (c1683 s h eq) (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 724 (c1577 s h eq) (add 1571 (c316 s h eq) (add 1667 (c565 s h eq) (add 1559 (c315 s h eq) (add 1664 (c1163 s h eq) (add 1601 (c382 s h eq) (add 1748 (c442 s h eq) (add 1790 (c443 s h eq) (add 1655 (c441 s h eq) (add 1595 (c440 s h eq) (add 1607 (c318 s h eq) (add 1577 (c857 s h eq) (add 1643 (c561 s h eq) (add 593 (c454 s h eq) (add 531 (c319 s h eq) (add 1613 (c560 s h eq) (add 1649 (c562 s h eq) (add 459 (c591 s h eq) (add 725 (c1034 s h eq) (add 1661 (c1533 s h eq) (add 677 (c1527 s h eq) (add 447 (c564 s h eq) (add 639 (c642 s h eq) (add 627 (c512 s h eq) (add 636 (c513 s h eq) (add 687 (c516 s h eq) (add 688 (c1258 s h eq) (add 508 (c1024 s h eq) (add 495 (c1612 s h eq) (add 490 (c1472 s h eq) (add 0 (c1419 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1781 : Cut (present s) (2^1557) (2^1569 ||| 2^891 ||| 2^801 ||| 2^591) := propagate (add 1605 (c1747 s h eq) (add 1558 (c1681 s h eq) (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 724 (c1577 s h eq) (add 592 (c1696 s h eq) (add 874 (c1752 s h eq) (add 593 (c454 s h eq) (add 845 (c1778 s h eq) (add 851 (c1779 s h eq) (add 893 (c1780 s h eq) (add 803 (c1770 s h eq) (add 508 (c784 s h eq) (add 725 (c1031 s h eq) (add 688 (c1260 s h eq) (add 490 (c544 s h eq) (add 677 (c1527 s h eq) (add 0 (c1472 s h eq) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1782 : Cut (present s) (2^639 ||| 2^1034 ||| 2^1641) (2^940 ||| 2^874 ||| 2^850 ||| 2^849 ||| 2^831 ||| 2^826 ||| 2^808) := propagate (add 1032 (c1685 s h eq) (add 939 (c1684 s h eq) (add 916 (c1686 s h eq) (add 1024 (c649 s h eq) (add 895 (c390 s h eq) (add 593 (c457 s h eq) (add 855 (c1762 s h eq) (add 856 (c1757 s h eq) (add 892 (c1756 s h eq) (add 790 (c338 s h eq) (add 832 (c936 s h eq) (add 898 (c939 s h eq) (add 1021 (c951 s h eq) (add 1033 (c953 s h eq) (add 0 (c1620 s h eq) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1783 : Cut (present s) (2^639 ||| 2^1641) (2^1613 ||| 2^1607 ||| 2^1595 ||| 2^1571 ||| 2^940 ||| 2^893 ||| 2^874 ||| 2^850 ||| 2^849 ||| 2^845 ||| 2^826 ||| 2^808) := propagate (add 1558 (c1681 s h eq) (add 1583 (c1683 s h eq) (add 593 (c457 s h eq) (add 855 (c1762 s h eq) (add 851 (c1779 s h eq) (add 857 (c1753 s h eq) (add 803 (c724 s h eq) (add 831 (c1357 s h eq) (add 941 (c1699 s h eq) (add 1559 (c363 s h eq) (add 1667 (c1011 s h eq) (add 1664 (c1010 s h eq) (add 1661 (c1009 s h eq) (add 1655 (c1008 s h eq) (add 1649 (c1007 s h eq) (add 1643 (c1006 s h eq) (add 1577 (c1005 s h eq) (add 1034 (c1782 s h eq) (add 833 (c1530 s h eq) (add 1601 (c294 s h eq) (add 1748 (c322 s h eq) (add 1790 (c1533 s h eq) (add 0 (c1026 s h eq) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1784 : Cut (present s) (2^447 ||| 2^833) (2^1667 ||| 2^1664 ||| 2^1661 ||| 2^1655 ||| 2^1649 ||| 2^1643 ||| 2^1613 ||| 2^1607 ||| 2^1595 ||| 2^1577 ||| 2^1571 ||| 2^1559) := propagate (add 1583 (c1683 s h eq) (add 1601 (c294 s h eq) (add 1748 (c322 s h eq) (add 1790 (c1012 s h eq) (add 0 (c1533 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1785 : Cut (present s) (2^677 ||| 2^1641) (2^1571 ||| 2^891 ||| 2^874 ||| 2^845 ||| 2^801 ||| 2^591 ||| 2^405) := propagate (add 724 (c1577 s h eq) (add 1558 (c1681 s h eq) (add 1032 (c1685 s h eq) (add 939 (c1684 s h eq) (add 916 (c1686 s h eq) (add 593 (c457 s h eq) (add 851 (c1779 s h eq) (add 855 (c1762 s h eq) (add 856 (c1757 s h eq) (add 892 (c1756 s h eq) (add 857 (c1753 s h eq) (add 1559 (c363 s h eq) (add 688 (c1291 s h eq) (add 1667 (c1011 s h eq) (add 1664 (c1010 s h eq) (add 1661 (c1009 s h eq) (add 1655 (c1008 s h eq) (add 1649 (c1007 s h eq) (add 1643 (c1006 s h eq) (add 1577 (c1005 s h eq) (add 531 (c732 s h eq) (add 489 (c731 s h eq) (add 417 (c726 s h eq) (add 803 (c724 s h eq) (add 790 (c338 s h eq) (add 849 (c489 s h eq) (add 808 (c497 s h eq) (add 826 (c498 s h eq) (add 1595 (c503 s h eq) (add 1613 (c505 s h eq) (add 627 (c512 s h eq) (add 636 (c513 s h eq) (add 675 (c514 s h eq) (add 678 (c515 s h eq) (add 687 (c516 s h eq) (add 696 (c517 s h eq) (add 723 (c518 s h eq) (add 1607 (c504 s h eq) (add 490 (c495 s h eq) (add 508 (c1472 s h eq) (add 459 (c791 s h eq) (add 507 (c792 s h eq) (add 513 (c793 s h eq) (add 850 (c983 s h eq) (add 495 (c985 s h eq) (add 893 (c979 s h eq) (add 831 (c1357 s h eq) (add 843 (c1528 s h eq) (add 941 (c1699 s h eq) (add 940 (c569 s h eq) (add 639 (c1783 s h eq) (add 447 (c1525 s h eq) (add 895 (c388 s h eq) (add 833 (c1784 s h eq) (add 1034 (c1530 s h eq) (add 832 (c936 s h eq) (add 898 (c939 s h eq) (add 1021 (c951 s h eq) (add 1024 (c952 s h eq) (add 1033 (c953 s h eq) (add 0 (c1620 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1786 : Cut (present s) 0 (2^688 ||| 2^677 ||| 2^593 ||| 2^591 ||| 2^531 ||| 2^489 ||| 2^417 ||| 2^405) := propagate (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 724 (c1577 s h eq) (add 725 (c1527 s h eq) (add 678 (c1561 s h eq) (add 490 (c253 s h eq) (add 447 (c1045 s h eq) (add 459 (c1046 s h eq) (add 513 (c1049 s h eq) (add 627 (c1052 s h eq) (add 636 (c1053 s h eq) (add 639 (c1054 s h eq) (add 675 (c1055 s h eq) (add 696 (c1058 s h eq) (add 723 (c1059 s h eq) (add 508 (c1444 s h eq) (add 507 (c792 s h eq) (add 687 (c1562 s h eq) (add 495 (c1569 s h eq) (add 0 (c1525 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1787 : Cut (present s) (2^845) 313675003817757175901925910922150324477609469337909568487494041525812249362648755894740695856188070914735923299453278928946811981376952385762145949853305392543674402523762578113465812870609678699992956595519811591374804349811418416791220124061323083215788531406088437760 := propagate (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 916 (c1686 s h eq) (add 1024 (c1776 s h eq) (add 1021 (c1739 s h eq) (add 850 (c374 s h eq) (add 843 (c1528 s h eq) (add 940 (c1726 s h eq) (add 1033 (c403 s h eq) (add 844 (c396 s h eq) (add 832 (c395 s h eq) (add 898 (c399 s h eq) (add 0 (c1529 s h eq) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1788 : Cut (present s) (2^639 ||| 2^845) 7485832059660281780795408171736567024284392158963124743189220226825526484395818326015258423972377677834606402596423873319748272857195650502075621505734703962055069806039340591838260691476451172011329745801343893948156715694096147320554360270141950670396883383837244268509481373439088326979532786196928575375794528626437977361885455607645642854787914387272215360171780696447325362699980827097287800136342106581650801196829138352057859804759021648202065691307972199392639913371919334049750326247134593024 := propagate (add 1583 (c1683 s h eq) (add 895 (c390 s h eq) (add 831 (c1787 s h eq) (add 1748 (c386 s h eq) (add 1790 (c644 s h eq) (add 1601 (c641 s h eq) (add 0 (c1533 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1789 : Cut (present s) 0 (2^1653 ||| 2^1569 ||| 2^891 ||| 2^801) := propagate (add 1605 (c1747 s h eq) (add 1581 (c1682 s h eq) (add 1558 (c1681 s h eq) (add 724 (c1577 s h eq) (add 1583 (c1683 s h eq) (add 592 (c1696 s h eq) (add 874 (c1752 s h eq) (add 591 (c1706 s h eq) (add 1599 (c1768 s h eq) (add 1557 (c1781 s h eq) (add 1571 (c1502 s h eq) (add 405 (c1535 s h eq) (add 1641 (c1531 s h eq) (add 790 (c338 s h eq) (add 802 (c339 s h eq) (add 593 (c457 s h eq) (add 417 (c726 s h eq) (add 489 (c731 s h eq) (add 531 (c732 s h eq) (add 1577 (c1005 s h eq) (add 1643 (c1006 s h eq) (add 1649 (c1007 s h eq) (add 1655 (c1008 s h eq) (add 1661 (c1009 s h eq) (add 1664 (c1010 s h eq) (add 1667 (c1011 s h eq) (add 688 (c1291 s h eq) (add 1559 (c363 s h eq) (add 892 (c1756 s h eq) (add 856 (c1757 s h eq) (add 855 (c1762 s h eq) (add 677 (c1786 s h eq) (add 849 (c489 s h eq) (add 808 (c497 s h eq) (add 826 (c498 s h eq) (add 1595 (c503 s h eq) (add 1613 (c505 s h eq) (add 627 (c512 s h eq) (add 636 (c513 s h eq) (add 675 (c514 s h eq) (add 678 (c515 s h eq) (add 687 (c516 s h eq) (add 696 (c517 s h eq) (add 723 (c518 s h eq) (add 1607 (c504 s h eq) (add 490 (c495 s h eq) (add 845 (c1785 s h eq) (add 508 (c1472 s h eq) (add 459 (c1422 s h eq) (add 507 (c792 s h eq) (add 513 (c793 s h eq) (add 495 (c985 s h eq) (add 639 (c1788 s h eq) (add 447 (c1525 s h eq) (add 895 (c388 s h eq) (add 831 (c1787 s h eq) (add 1748 (c386 s h eq) (add 1601 (c1015 s h eq) (add 1790 (c1016 s h eq) (add 0 (c1533 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1790 : Cut (present s) (2^1653) 0 := propagate (add 1032 (c1685 s h eq) (add 939 (c1684 s h eq) (add 849 (c345 s h eq) (add 855 (c1161 s h eq) (add 0 (c1604 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1791 : Cut (present s) (2^677 ||| 2^845) (2^891 ||| 2^801) := propagate (add 1653 (c1790 s h eq) (add 724 (c1577 s h eq) (add 1032 (c1685 s h eq) (add 939 (c1684 s h eq) (add 916 (c1686 s h eq) (add 1569 (c1789 s h eq) (add 688 (c1261 s h eq) (add 490 (c254 s h eq) (add 508 (c1472 s h eq) (add 850 (c983 s h eq) (add 856 (c1751 s h eq) (add 892 (c1750 s h eq) (add 808 (c497 s h eq) (add 1021 (c1241 s h eq) (add 940 (c1240 s h eq) (add 826 (c1238 s h eq) (add 895 (c822 s h eq) (add 802 (c812 s h eq) (add 874 (c423 s h eq) (add 790 (c406 s h eq) (add 849 (c343 s h eq) (add 843 (c1017 s h eq) (add 855 (c997 s h eq) (add 1024 (c1776 s h eq) (add 831 (c1787 s h eq) (add 898 (c1013 s h eq) (add 844 (c1412 s h eq) (add 832 (c372 s h eq) (add 1033 (c381 s h eq) (add 0 (c1529 s h eq) (nil (present s)))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1792 : Cut (present s) (2^843 ||| 2^1569) 92221657818436806066513356287476968834604431253089459483929690735238978517922672019155487675665638171137010815594947978110752147684585045483554527539090781034822936877288824199867256393681197081552794841657079649050616609744281355687525992097487629432904830903535940771691459185484934882735718471837617624186880 := propagate (add 1032 (c1685 s h eq) (add 939 (c1684 s h eq) (add 916 (c1686 s h eq) (add 831 (c1357 s h eq) (add 1021 (c1241 s h eq) (add 940 (c1240 s h eq) (add 826 (c1238 s h eq) (add 941 (c899 s h eq) (add 895 (c822 s h eq) (add 802 (c812 s h eq) (add 874 (c423 s h eq) (add 790 (c406 s h eq) (add 849 (c343 s h eq) (add 844 (c1529 s h eq) (add 1034 (c1620 s h eq) (add 833 (c303 s h eq) (add 0 (c1530 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1793 : Cut (present s) (2^1033) (2^941 ||| 2^893 ||| 2^857 ||| 2^851 ||| 2^845 ||| 2^803) := propagate (add 833 (c314 s h eq) (add 1034 (c953 s h eq) (add 0 (c1530 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1794 : Cut (present s) (2^832) (2^941 ||| 2^893 ||| 2^857 ||| 2^851 ||| 2^845 ||| 2^803) := propagate (add 833 (c290 s h eq) (add 1034 (c936 s h eq) (add 0 (c1530 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1795 : Cut (present s) (2^1024) (2^941 ||| 2^893 ||| 2^857 ||| 2^851 ||| 2^845 ||| 2^803) := propagate (add 833 (c313 s h eq) (add 1034 (c952 s h eq) (add 0 (c1530 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1796 : Cut (present s) (2^677) (2^891 ||| 2^855 ||| 2^801) := propagate (add 724 (c1577 s h eq) (add 1653 (c1790 s h eq) (add 939 (c1684 s h eq) (add 1032 (c1685 s h eq) (add 1569 (c1789 s h eq) (add 941 (c899 s h eq) (add 851 (c491 s h eq) (add 857 (c492 s h eq) (add 688 (c1261 s h eq) (add 490 (c254 s h eq) (add 508 (c1472 s h eq) (add 803 (c784 s h eq) (add 893 (c979 s h eq) (add 845 (c1791 s h eq) (add 1024 (c1795 s h eq) (add 832 (c1794 s h eq) (add 1033 (c1793 s h eq) (add 831 (c1357 s h eq) (add 850 (c983 s h eq) (add 856 (c1751 s h eq) (add 892 (c1750 s h eq) (add 808 (c497 s h eq) (add 849 (c343 s h eq) (add 843 (c1528 s h eq) (add 898 (c1001 s h eq) (add 0 (c1792 s h eq) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1797 : Cut (present s) (2^677) (2^891 ||| 2^801) := propagate (add 1653 (c1790 s h eq) (add 724 (c1577 s h eq) (add 1569 (c1789 s h eq) (add 688 (c1261 s h eq) (add 941 (c899 s h eq) (add 490 (c254 s h eq) (add 851 (c491 s h eq) (add 857 (c492 s h eq) (add 508 (c1472 s h eq) (add 803 (c784 s h eq) (add 893 (c979 s h eq) (add 845 (c1791 s h eq) (add 855 (c1796 s h eq) (add 833 (c285 s h eq) (add 1034 (c1022 s h eq) (add 0 (c1530 s h eq) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1798 : Cut (present s) 0 (2^891 ||| 2^801) := propagate (add 491 (c1746 s h eq) (add 509 (c1538 s h eq) (add 1653 (c1790 s h eq) (add 1569 (c1789 s h eq) (add 489 (c975 s h eq) (add 405 (c987 s h eq) (add 725 (c1036 s h eq) (add 688 (c1261 s h eq) (add 417 (c1294 s h eq) (add 677 (c1797 s h eq) (add 593 (c1527 s h eq) (add 447 (c963 s h eq) (add 495 (c964 s h eq) (add 531 (c965 s h eq) (add 627 (c967 s h eq) (add 636 (c968 s h eq) (add 639 (c969 s h eq) (add 675 (c970 s h eq) (add 678 (c971 s h eq) (add 687 (c972 s h eq) (add 723 (c974 s h eq) (add 508 (c1587 s h eq) (add 459 (c791 s h eq) (add 507 (c792 s h eq) (add 513 (c793 s h eq) (add 696 (c973 s h eq) (add 591 (c1525 s h eq) (add 0 (c966 s h eq) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1799 : Cut (present s) (2^593) (2^1569) := propagate (add 1558 (c1681 s h eq) (add 1653 (c1790 s h eq) (add 1605 (c1747 s h eq) (add 1581 (c1682 s h eq) (add 1599 (c455 s h eq) (add 1641 (c457 s h eq) (add 1557 (c454 s h eq) (add 0 (c1531 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c1800 : Cut (present s) (2^447 ||| 2^891 ||| 2^1599) 0 := propagate (add 724 (c1577 s h eq) (add 491 (c1746 s h eq) (add 509 (c1538 s h eq) (add 1558 (c1681 s h eq) (add 725 (c1030 s h eq) (add 1569 (c347 s h eq) (add 593 (c1799 s h eq) (add 677 (c1527 s h eq) (add 688 (c1258 s h eq) (add 508 (c978 s h eq) (add 490 (c1472 s h eq) (add 803 (c582 s h eq) (add 845 (c1442 s h eq) (add 893 (c577 s h eq) (add 857 (c576 s h eq) (add 851 (c575 s h eq) (add 941 (c451 s h eq) (add 833 (c328 s h eq) (add 1034 (c583 s h eq) (add 0 (c1530 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1801 : Cut (present s) (2^891 ||| 2^1599) 0 := propagate (add 1653 (c1790 s h eq) (add 1605 (c1747 s h eq) (add 491 (c1746 s h eq) (add 509 (c1538 s h eq) (add 724 (c1577 s h eq) (add 1032 (c1685 s h eq) (add 939 (c1684 s h eq) (add 916 (c1686 s h eq) (add 725 (c1030 s h eq) (add 1569 (c347 s h eq) (add 593 (c1799 s h eq) (add 677 (c1527 s h eq) (add 688 (c1258 s h eq) (add 508 (c978 s h eq) (add 490 (c1472 s h eq) (add 845 (c1442 s h eq) (add 531 (c1579 s h eq) (add 687 (c516 s h eq) (add 636 (c513 s h eq) (add 627 (c512 s h eq) (add 808 (c497 s h eq) (add 790 (c496 s h eq) (add 849 (c489 s h eq) (add 855 (c1762 s h eq) (add 856 (c1757 s h eq) (add 591 (c1706 s h eq) (add 893 (c577 s h eq) (add 857 (c576 s h eq) (add 851 (c575 s h eq) (add 941 (c451 s h eq) (add 940 (c438 s h eq) (add 898 (c436 s h eq) (add 895 (c435 s h eq) (add 892 (c434 s h eq) (add 874 (c433 s h eq) (add 850 (c431 s h eq) (add 495 (c427 s h eq) (add 459 (c426 s h eq) (add 826 (c352 s h eq) (add 1033 (c325 s h eq) (add 831 (c367 s h eq) (add 803 (c582 s h eq) (add 832 (c1794 s h eq) (add 1024 (c1795 s h eq) (add 447 (c1800 s h eq) (add 639 (c1419 s h eq) (add 833 (c332 s h eq) (add 1021 (c648 s h eq) (add 1034 (c1530 s h eq) (add 0 (c1620 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1802 : Cut (present s) (2^891) 0 := propagate (add 509 (c1538 s h eq) (add 491 (c1746 s h eq) (add 724 (c1577 s h eq) (add 1653 (c1790 s h eq) (add 1605 (c1747 s h eq) (add 1581 (c1682 s h eq) (add 1558 (c1681 s h eq) (add 1583 (c1683 s h eq) (add 1569 (c347 s h eq) (add 1571 (c353 s h eq) (add 1613 (c355 s h eq) (add 417 (c361 s h eq) (add 459 (c426 s h eq) (add 495 (c427 s h eq) (add 507 (c428 s h eq) (add 725 (c1030 s h eq) (add 591 (c1706 s h eq) (add 593 (c1799 s h eq) (add 677 (c1527 s h eq) (add 1577 (c502 s h eq) (add 1595 (c503 s h eq) (add 627 (c512 s h eq) (add 636 (c513 s h eq) (add 675 (c514 s h eq) (add 678 (c515 s h eq) (add 687 (c516 s h eq) (add 696 (c517 s h eq) (add 723 (c518 s h eq) (add 688 (c1258 s h eq) (add 508 (c978 s h eq) (add 1607 (c504 s h eq) (add 490 (c1472 s h eq) (add 531 (c1579 s h eq) (add 405 (c260 s h eq) (add 489 (c262 s h eq) (add 513 (c266 s h eq) (add 1649 (c507 s h eq) (add 1643 (c506 s h eq) (add 1641 (c495 s h eq) (add 1599 (c1801 s h eq) (add 1557 (c1531 s h eq) (add 1655 (c441 s h eq) (add 1790 (c443 s h eq) (add 1748 (c442 s h eq) (add 1601 (c382 s h eq) (add 1559 (c315 s h eq) (add 1667 (c565 s h eq) (add 1661 (c1512 s h eq) (add 639 (c1413 s h eq) (add 447 (c581 s h eq) (add 0 (c1525 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c1803 : Cut (present s) 0 (2^801) := propagate (add 891 (c1802 s h eq) (add 0 (c1798 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1804 : Cut (present s) (2^1569) 0 := propagate (add 801 (c1803 s h eq) (add 0 (c524 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1805 : Cut (present s) (2^1641) 0 := propagate (add 801 (c1803 s h eq) (add 0 (c527 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1806 : Cut (present s) (2^1571) 0 := propagate (add 801 (c1803 s h eq) (add 0 (c533 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1807 : Cut (present s) (2^1577) 0 := propagate (add 801 (c1803 s h eq) (add 0 (c534 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1808 : Cut (present s) (2^1655) 0 := propagate (add 801 (c1803 s h eq) (add 0 (c536 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1809 : Cut (present s) (2^1661) 0 := propagate (add 801 (c1803 s h eq) (add 0 (c537 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1810 : Cut (present s) (2^1664) 0 := propagate (add 801 (c1803 s h eq) (add 0 (c538 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1811 : Cut (present s) (2^1613) 0 := propagate (add 801 (c1803 s h eq) (add 0 (c766 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1812 : Cut (present s) (2^508) 0 := propagate (add 801 (c1803 s h eq) (add 0 (c783 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1813 : Cut (present s) (2^725) 0 := propagate (add 801 (c1803 s h eq) (add 0 (c1028 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1814 : Cut (present s) (2^688) 0 := propagate (add 801 (c1803 s h eq) (add 0 (c1259 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1815 : Cut (present s) (2^593) 0 := propagate (add 1569 (c1804 s h eq) (add 0 (c1799 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1816 : Cut (present s) 0 (2^677) := propagate (add 593 (c1815 s h eq) (add 725 (c1813 s h eq) (add 491 (c1746 s h eq) (add 509 (c1538 s h eq) (add 0 (c1527 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1817 : Cut (present s) (2^1595) 0 := propagate (add 677 (c1816 s h eq) (add 0 (c503 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1818 : Cut (present s) (2^1607) 0 := propagate (add 677 (c1816 s h eq) (add 1558 (c1681 s h eq) (add 0 (c504 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1819 : Cut (present s) 0 (2^490) := propagate (add 677 (c1816 s h eq) (add 508 (c1812 s h eq) (add 688 (c1814 s h eq) (add 724 (c1577 s h eq) (add 0 (c1472 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c1820 : Cut (present s) (2^1649) 0 := propagate (add 490 (c1819 s h eq) (add 0 (c507 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1821 : Cut (present s) (2^1643) 0 := propagate (add 490 (c1819 s h eq) (add 677 (c1816 s h eq) (add 0 (c506 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c1822 : Cut (present s) (2^1559) 0 := propagate (add 490 (c1819 s h eq) (add 1558 (c1681 s h eq) (add 801 (c1803 s h eq) (add 0 (c532 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1823 : Cut (present s) (2^1557) 0 := propagate (add 490 (c1819 s h eq) (add 1558 (c1681 s h eq) (add 801 (c1803 s h eq) (add 0 (c523 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1824 : Cut (present s) (2^1667) 0 := propagate (add 490 (c1819 s h eq) (add 1558 (c1681 s h eq) (add 801 (c1803 s h eq) (add 0 (c539 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c1825 : Cut (present s) 0 (2^1599) := propagate (add 1557 (c1823 s h eq) (add 1569 (c1804 s h eq) (add 1581 (c1682 s h eq) (add 1605 (c1747 s h eq) (add 1641 (c1805 s h eq) (add 1653 (c1790 s h eq) (add 0 (c1531 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c1826 : Cut (present s) (2^1601) 0 := propagate (add 1599 (c1825 s h eq) (add 0 (c409 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1827 : Cut (present s) (2^1748) 0 := propagate (add 1599 (c1825 s h eq) (add 0 (c413 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1828 : Cut (present s) (2^1790) 0 := propagate (add 1599 (c1825 s h eq) (add 0 (c414 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c1829 : Cut (present s) 0 0 := propagate (add 1790 (c1828 s h eq) (add 1748 (c1827 s h eq) (add 1661 (c1809 s h eq) (add 1664 (c1810 s h eq) (add 1649 (c1820 s h eq) (add 1607 (c1818 s h eq) (add 1613 (c1811 s h eq) (add 1583 (c1683 s h eq) (add 1571 (c1806 s h eq) (add 1595 (c1817 s h eq) (add 1667 (c1824 s h eq) (add 1559 (c1822 s h eq) (add 1577 (c1807 s h eq) (add 1601 (c1826 s h eq) (add 1643 (c1821 s h eq) (add 1655 (c1808 s h eq) (add 0 (c1533 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
theorem close : False := c1829 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch5x33
