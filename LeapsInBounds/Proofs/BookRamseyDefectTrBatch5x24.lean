module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch5x24
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 5) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 8658233440)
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
private theorem c9 : Cut (present s) (2^405) 0 := oneCut s h eq 405 4664 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^423) 0 := oneCut s h eq 423 5132 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^441) 0 := oneCut s h eq 441 5138 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^459) 0 := oneCut s h eq 459 4422 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^498) 0 := oneCut s h eq 498 5254 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^507) 0 := oneCut s h eq 507 4422 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^508) 0 := oneCut s h eq 508 4422 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^509) 0 := oneCut s h eq 509 4422 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^510) 0 := oneCut s h eq 510 5176 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^513) 0 := oneCut s h eq 513 5161 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^516) 0 := oneCut s h eq 516 1032 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^519) 0 := oneCut s h eq 519 1032 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^531) 0 := oneCut s h eq 531 4422 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^532) 0 := oneCut s h eq 532 4422 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^533) 0 := oneCut s h eq 533 4422 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^534) 0 := oneCut s h eq 534 1040 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^537) 0 := oneCut s h eq 537 1040 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^540) 0 := oneCut s h eq 540 5176 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^543) 0 := oneCut s h eq 543 5169 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^552) 0 := oneCut s h eq 552 4280 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^555) 0 := oneCut s h eq 555 4153 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^585) 0 := oneCut s h eq 585 4664 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^586) 0 := oneCut s h eq 586 4664 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^587) 0 := oneCut s h eq 587 4664 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^591) 0 := oneCut s h eq 591 4664 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^592) 0 := oneCut s h eq 592 4664 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^593) 0 := oneCut s h eq 593 4664 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^594) 0 := oneCut s h eq 594 4294 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^597) 0 := oneCut s h eq 597 4167 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^606) 0 := oneCut s h eq 606 5190 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^609) 0 := oneCut s h eq 609 5187 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^612) 0 := oneCut s h eq 612 1028 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^615) 0 := oneCut s h eq 615 1028 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^630) 0 := oneCut s h eq 630 1026 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^633) 0 := oneCut s h eq 633 1026 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^636) 0 := oneCut s h eq 636 5190 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^639) 0 := oneCut s h eq 639 5189 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^648) 0 := oneCut s h eq 648 5272 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^675) 0 := oneCut s h eq 675 5217 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^676) 0 := oneCut s h eq 676 5217 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^677) 0 := oneCut s h eq 677 5217 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^678) 0 := oneCut s h eq 678 5442 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^679) 0 := oneCut s h eq 679 5266 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^680) 0 := oneCut s h eq 680 5266 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^681) 0 := oneCut s h eq 681 5187 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^682) 0 := oneCut s h eq 682 5187 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^683) 0 := oneCut s h eq 683 5187 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^684) 0 := oneCut s h eq 684 5444 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^685) 0 := oneCut s h eq 685 5260 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^686) 0 := oneCut s h eq 686 5260 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^687) 0 := oneCut s h eq 687 5189 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^688) 0 := oneCut s h eq 688 5189 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^689) 0 := oneCut s h eq 689 5189 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^696) 0 := oneCut s h eq 696 5672 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^697) 0 := oneCut s h eq 697 5260 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^698) 0 := oneCut s h eq 698 5260 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^699) 0 := oneCut s h eq 699 5161 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^700) 0 := oneCut s h eq 700 5161 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^701) 0 := oneCut s h eq 701 5161 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^702) 0 := oneCut s h eq 702 5262 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^705) 0 := oneCut s h eq 705 5161 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^708) 0 := oneCut s h eq 708 4204 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^711) 0 := oneCut s h eq 711 4204 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^720) 0 := oneCut s h eq 720 5680 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^721) 0 := oneCut s h eq 721 5266 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^722) 0 := oneCut s h eq 722 5266 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^723) 0 := oneCut s h eq 723 5169 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^724) 0 := oneCut s h eq 724 5169 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^725) 0 := oneCut s h eq 725 5169 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^726) 0 := oneCut s h eq 726 4210 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^729) 0 := oneCut s h eq 729 4210 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^732) 0 := oneCut s h eq 732 5270 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^735) 0 := oneCut s h eq 735 5169 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^790) 0 := oneCut s h eq 790 4422 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^807) 0 := oneCut s h eq 807 5388 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^809) 0 := oneCut s h eq 809 5388 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^811) 0 := oneCut s h eq 811 4422 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^814) 0 := oneCut s h eq 814 4422 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^825) 0 := oneCut s h eq 825 5394 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^827) 0 := oneCut s h eq 827 5394 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^835) 0 := oneCut s h eq 835 4422 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^838) 0 := oneCut s h eq 838 4422 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^846) 0 := oneCut s h eq 846 5394 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^847) 0 := oneCut s h eq 847 5266 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^848) 0 := oneCut s h eq 848 5266 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^852) 0 := oneCut s h eq 852 5388 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^853) 0 := oneCut s h eq 853 5260 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^854) 0 := oneCut s h eq 854 5260 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^891) 0 := oneCut s h eq 891 1056 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^892) 0 := oneCut s h eq 892 1056 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^893) 0 := oneCut s h eq 893 1056 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^898) 0 := oneCut s h eq 898 1056 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^901) 0 := oneCut s h eq 901 5132 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^904) 0 := oneCut s h eq 904 5133 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^915) 0 := oneCut s h eq 915 1056 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^916) 0 := oneCut s h eq 916 1056 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^917) 0 := oneCut s h eq 917 1056 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^919) 0 := oneCut s h eq 919 5138 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^922) 0 := oneCut s h eq 922 5139 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^928) 0 := oneCut s h eq 928 1056 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^936) 0 := oneCut s h eq 936 4664 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^937) 0 := oneCut s h eq 937 4664 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^938) 0 := oneCut s h eq 938 4664 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^939) 0 := oneCut s h eq 939 4153 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^940) 0 := oneCut s h eq 940 4153 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^941) 0 := oneCut s h eq 941 4153 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^943) 0 := oneCut s h eq 943 4154 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^946) 0 := oneCut s h eq 946 4153 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^949) 0 := oneCut s h eq 949 4156 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^952) 0 := oneCut s h eq 952 4153 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^970) 0 := oneCut s h eq 970 320 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^976) 0 := oneCut s h eq 976 320 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^987) 0 := oneCut s h eq 987 320 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^988) 0 := oneCut s h eq 988 320 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^989) 0 := oneCut s h eq 989 320 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^991) 0 := oneCut s h eq 991 320 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^994) 0 := oneCut s h eq 994 320 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^997) 0 := oneCut s h eq 997 320 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^1000) 0 := oneCut s h eq 1000 320 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^1011) 0 := oneCut s h eq 1011 320 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^1012) 0 := oneCut s h eq 1012 320 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^1013) 0 := oneCut s h eq 1013 320 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^1015) 0 := oneCut s h eq 1015 320 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^1018) 0 := oneCut s h eq 1018 320 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^1021) 0 := oneCut s h eq 1021 320 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^1024) 0 := oneCut s h eq 1024 320 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^1032) 0 := oneCut s h eq 1032 320 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^1033) 0 := oneCut s h eq 1033 320 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^1034) 0 := oneCut s h eq 1034 320 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^1035) 0 := oneCut s h eq 1035 320 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^1036) 0 := oneCut s h eq 1036 320 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^1037) 0 := oneCut s h eq 1037 320 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^1039) 0 := oneCut s h eq 1039 320 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^1042) 0 := oneCut s h eq 1042 320 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^1045) 0 := oneCut s h eq 1045 320 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^1048) 0 := oneCut s h eq 1048 320 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^1060) 0 := oneCut s h eq 1060 320 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^1081) 0 := oneCut s h eq 1081 320 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^1084) 0 := oneCut s h eq 1084 320 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^1105) 0 := oneCut s h eq 1105 320 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^1108) 0 := oneCut s h eq 1108 320 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^1323) 0 := oneCut s h eq 1323 4153 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^1419) 0 := oneCut s h eq 1419 320 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^1468) 0 := oneCut s h eq 1468 320 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^1492) 0 := oneCut s h eq 1492 320 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 5644 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 5644 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5644 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5260 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^1580) 0 := oneCut s h eq 1580 5260 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 5650 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 5650 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 5650 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 5266 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^1604) 0 := oneCut s h eq 1604 5266 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^1613) 0 := oneCut s h eq 1613 4422 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^1616) 0 := oneCut s h eq 1616 4664 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^1619) 0 := oneCut s h eq 1619 4664 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^1622) 0 := oneCut s h eq 1622 4664 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^1625) 0 := oneCut s h eq 1625 4664 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^1641) 0 := oneCut s h eq 1641 544 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^1642) 0 := oneCut s h eq 1642 544 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^1643) 0 := oneCut s h eq 1643 544 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 544 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 544 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^1649) 0 := oneCut s h eq 1649 544 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 544 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^1651) 0 := oneCut s h eq 1651 544 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^1652) 0 := oneCut s h eq 1652 544 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^1653) 0 := oneCut s h eq 1653 544 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^1654) 0 := oneCut s h eq 1654 544 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^1655) 0 := oneCut s h eq 1655 544 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^1661) 0 := oneCut s h eq 1661 4422 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^1664) 0 := oneCut s h eq 1664 544 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^1667) 0 := oneCut s h eq 1667 544 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^1670) 0 := oneCut s h eq 1670 544 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^1673) 0 := oneCut s h eq 1673 544 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^1676) 0 := oneCut s h eq 1676 544 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^1679) 0 := oneCut s h eq 1679 544 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^1685) 0 := oneCut s h eq 1685 4422 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^1688) 0 := oneCut s h eq 1688 544 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^1691) 0 := oneCut s h eq 1691 544 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^1694) 0 := oneCut s h eq 1694 544 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^1697) 0 := oneCut s h eq 1697 544 (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^1700) 0 := oneCut s h eq 1700 544 (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^1703) 0 := oneCut s h eq 1703 544 (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 1088 (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 1088 (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) (2^1739) 0 := oneCut s h eq 1739 1088 (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^1743) 0 := oneCut s h eq 1743 1088 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^1744) 0 := oneCut s h eq 1744 1088 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^1745) 0 := oneCut s h eq 1745 1088 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^1746) 0 := oneCut s h eq 1746 4422 (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^1747) 0 := oneCut s h eq 1747 4422 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^1748) 0 := oneCut s h eq 1748 4422 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 4167 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 4167 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^1751) 0 := oneCut s h eq 1751 4167 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^1763) 0 := oneCut s h eq 1763 1088 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^1766) 0 := oneCut s h eq 1766 5132 (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^1769) 0 := oneCut s h eq 1769 5133 (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^1772) 0 := oneCut s h eq 1772 4174 (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^1775) 0 := oneCut s h eq 1775 4167 (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^1784) 0 := oneCut s h eq 1784 5138 (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) (2^1787) 0 := oneCut s h eq 1787 5139 (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^1793) 0 := oneCut s h eq 1793 1088 (by decide +kernel)
include s h eq in
private theorem c215 : Cut (present s) (2^1796) 0 := oneCut s h eq 1796 4182 (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^1799) 0 := oneCut s h eq 1799 4167 (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^1829) 0 := oneCut s h eq 1829 544 (by decide +kernel)
include s h eq in
private theorem c218 : Cut (present s) (2^1832) 0 := oneCut s h eq 1832 544 (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) (2^1835) 0 := oneCut s h eq 1835 544 (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^1838) 0 := oneCut s h eq 1838 544 (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^1841) 0 := oneCut s h eq 1841 544 (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 544 (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) (2^2133) 0 := oneCut s h eq 2133 4167 (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) (2^2219) 0 := oneCut s h eq 2219 544 (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) (2^2225) 0 := oneCut s h eq 2225 544 (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 4422 (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 4422 (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 4664 (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^2393) 0 := oneCut s h eq 2393 4664 (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) (2^490 ||| 2^491) 0 := pairCut s h eq 491 490 8519810 (by decide +kernel)
include s h eq in
private theorem c231 : Cut (present s) (2^490 ||| 2^1582) 0 := pairCut s h eq 1582 490 75502668 (by decide +kernel)
include s h eq in
private theorem c232 : Cut (present s) (2^417 ||| 2^490) 0 := pairCut s h eq 417 490 8519810 (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^489 ||| 2^490) 0 := pairCut s h eq 489 490 8519810 (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) (2^490 ||| 2^501) 0 := pairCut s h eq 501 490 8519810 (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^490 ||| 2^808) 0 := pairCut s h eq 808 490 471929868 (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) (2^490 ||| 2^826) 0 := pairCut s h eq 826 490 67247122 (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^497 ||| 2^849) 0 := pairCut s h eq 849 497 69211410 (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^490 ||| 2^855) 0 := pairCut s h eq 855 490 69211404 (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) (2^497 ||| 2^851) 0 := pairCut s h eq 851 497 69211410 (by decide +kernel)
include s h eq in
private theorem c240 : Cut (present s) (2^497 ||| 2^857) 0 := pairCut s h eq 857 497 67378316 (by decide +kernel)
include s h eq in
private theorem c241 : Cut (present s) (2^831 ||| 2^833) 0 := pairCut s h eq 831 833 17039620 (by decide +kernel)
include s h eq in
private theorem c242 : Cut (present s) (2^833 ||| 2^855) 0 := pairCut s h eq 855 833 17039620 (by decide +kernel)
include s h eq in
private theorem c243 : Cut (present s) (2^808 ||| 2^833) 0 := pairCut s h eq 808 833 17039620 (by decide +kernel)
include s h eq in
private theorem c244 : Cut (present s) (2^832 ||| 2^833) 0 := pairCut s h eq 832 833 17039620 (by decide +kernel)
include s h eq in
private theorem c245 : Cut (present s) (2^833 ||| 2^1559) 0 := pairCut s h eq 1559 833 424025408 (by decide +kernel)
include s h eq in
private theorem c246 : Cut (present s) (2^833 ||| 2^1595) 0 := pairCut s h eq 1595 833 68163908 (by decide +kernel)
include s h eq in
private theorem c247 : Cut (present s) (2^833 ||| 2^1601) 0 := pairCut s h eq 1601 833 201333856 (by decide +kernel)
include s h eq in
private theorem c248 : Cut (present s) (2^833 ||| 2^1607) 0 := pairCut s h eq 1607 833 68164704 (by decide +kernel)
include s h eq in
private theorem c249 : Cut (present s) (2^801 ||| 2^1557) 0 := pairCut s h eq 1557 801 424025408 (by decide +kernel)
include s h eq in
private theorem c250 : Cut (present s) (2^801 ||| 2^1569) 0 := pairCut s h eq 1569 801 201333856 (by decide +kernel)
include s h eq in
private theorem c251 : Cut (present s) (2^801 ||| 2^1581) 0 := pairCut s h eq 1581 801 67640416 (by decide +kernel)
include s h eq in
private theorem c252 : Cut (present s) (2^801 ||| 2^1605) 0 := pairCut s h eq 1605 801 424023600 (by decide +kernel)
include s h eq in
private theorem c253 : Cut (present s) (2^801 ||| 2^802) 0 := pairCut s h eq 802 801 16908546 (by decide +kernel)
include s h eq in
private theorem c254 : Cut (present s) (2^801 ||| 2^826) 0 := pairCut s h eq 826 801 16908546 (by decide +kernel)
include s h eq in
private theorem c255 : Cut (present s) (2^801 ||| 2^833 ||| 2^844) 0 := manyCut s h eq {801,833,844} {0} {1} 0 (by decide +kernel)
include s h eq in
private theorem c256 : Cut (present s) (2^801 ||| 2^850) 0 := pairCut s h eq 850 801 16908546 (by decide +kernel)
include s h eq in
private theorem c257 : Cut (present s) (2^833 ||| 2^856) 0 := pairCut s h eq 856 833 17039620 (by decide +kernel)
include s h eq in
private theorem c258 : Cut (present s) (2^801 ||| 2^874) 0 := pairCut s h eq 874 801 16908546 (by decide +kernel)
include s h eq in
private theorem c259 : Cut (present s) (2^833 ||| 2^880) 0 := pairCut s h eq 880 833 17039620 (by decide +kernel)
include s h eq in
private theorem c260 : Cut (present s) (2^801 ||| 2^895) 0 := pairCut s h eq 895 801 16908546 (by decide +kernel)
include s h eq in
private theorem c261 : Cut (present s) (2^801 ||| 2^925) 0 := pairCut s h eq 925 801 83891760 (by decide +kernel)
include s h eq in
private theorem c262 : Cut (present s) (2^843 ||| 2^1569) 0 := pairCut s h eq 1569 843 372776480 (by decide +kernel)
include s h eq in
private theorem c263 : Cut (present s) (2^833 ||| 2^1581) 0 := pairCut s h eq 1581 833 424023592 (by decide +kernel)
include s h eq in
private theorem c264 : Cut (present s) (2^843 ||| 2^1599) 0 := pairCut s h eq 1599 843 372776480 (by decide +kernel)
include s h eq in
private theorem c265 : Cut (present s) (2^802 ||| 2^833 ||| 2^843) 0 := manyCut s h eq {802,833,843} {0} {1} 0 (by decide +kernel)
include s h eq in
private theorem c266 : Cut (present s) (2^843 ||| 2^844) 0 := pairCut s h eq 844 843 1572888 (by decide +kernel)
include s h eq in
private theorem c267 : Cut (present s) (2^843 ||| 2^850) 0 := pairCut s h eq 850 843 1572888 (by decide +kernel)
include s h eq in
private theorem c268 : Cut (present s) (2^843 ||| 2^856) 0 := pairCut s h eq 856 843 1572888 (by decide +kernel)
include s h eq in
private theorem c269 : Cut (present s) (2^833 ||| 2^895) 0 := pairCut s h eq 895 833 83891752 (by decide +kernel)
include s h eq in
private theorem c270 : Cut (present s) (2^833 ||| 2^925) 0 := pairCut s h eq 925 833 17039620 (by decide +kernel)
include s h eq in
private theorem c271 : Cut (present s) (2^843 ||| 2^845) 0 := pairCut s h eq 843 845 1572888 (by decide +kernel)
include s h eq in
private theorem c272 : Cut (present s) (2^845 ||| 2^849) 0 := pairCut s h eq 849 845 1572888 (by decide +kernel)
include s h eq in
private theorem c273 : Cut (present s) (2^845 ||| 2^855) 0 := pairCut s h eq 855 845 1572888 (by decide +kernel)
include s h eq in
private theorem c274 : Cut (present s) (2^801 ||| 2^832 ||| 2^845) 0 := manyCut s h eq {801,832,845} {0} {1} 0 (by decide +kernel)
include s h eq in
private theorem c275 : Cut (present s) (2^844 ||| 2^845) 0 := pairCut s h eq 844 845 1572888 (by decide +kernel)
include s h eq in
private theorem c276 : Cut (present s) (2^845 ||| 2^856) 0 := pairCut s h eq 856 845 1572888 (by decide +kernel)
include s h eq in
private theorem c277 : Cut (present s) (2^497 ||| 2^880) 0 := pairCut s h eq 880 497 69211173 (by decide +kernel)
include s h eq in
private theorem c278 : Cut (present s) (2^831 ||| 2^1557) 0 := pairCut s h eq 1557 831 424025408 (by decide +kernel)
include s h eq in
private theorem c279 : Cut (present s) (2^831 ||| 2^1581) 0 := pairCut s h eq 1581 831 424023592 (by decide +kernel)
include s h eq in
private theorem c280 : Cut (present s) (2^831 ||| 2^1599) 0 := pairCut s h eq 1599 831 201333856 (by decide +kernel)
include s h eq in
private theorem c281 : Cut (present s) (2^831 ||| 2^1605) 0 := pairCut s h eq 1605 831 68164704 (by decide +kernel)
include s h eq in
private theorem c282 : Cut (present s) (2^802 ||| 2^831 ||| 2^845) 0 := manyCut s h eq {802,831,845} {0} {1} 0 (by decide +kernel)
include s h eq in
private theorem c283 : Cut (present s) (2^808 ||| 2^831) 0 := pairCut s h eq 808 831 17039620 (by decide +kernel)
include s h eq in
private theorem c284 : Cut (present s) (2^831 ||| 2^832) 0 := pairCut s h eq 832 831 17039620 (by decide +kernel)
include s h eq in
private theorem c285 : Cut (present s) (2^845 ||| 2^850) 0 := pairCut s h eq 850 845 1572888 (by decide +kernel)
include s h eq in
private theorem c286 : Cut (present s) (2^831 ||| 2^856) 0 := pairCut s h eq 856 831 17039620 (by decide +kernel)
include s h eq in
private theorem c287 : Cut (present s) (2^831 ||| 2^880) 0 := pairCut s h eq 880 831 17039620 (by decide +kernel)
include s h eq in
private theorem c288 : Cut (present s) (2^831 ||| 2^895) 0 := pairCut s h eq 895 831 83891752 (by decide +kernel)
include s h eq in
private theorem c289 : Cut (present s) (2^831 ||| 2^925) 0 := pairCut s h eq 925 831 17039620 (by decide +kernel)
include s h eq in
private theorem c290 : Cut (present s) (2^605 ||| 2^851) 0 := pairCut s h eq 851 605 75502642 (by decide +kernel)
include s h eq in
private theorem c291 : Cut (present s) (2^605 ||| 2^857) 0 := pairCut s h eq 857 605 75504780 (by decide +kernel)
include s h eq in
private theorem c292 : Cut (present s) (2^801 ||| 2^803) 0 := pairCut s h eq 801 803 16908546 (by decide +kernel)
include s h eq in
private theorem c293 : Cut (present s) (2^803 ||| 2^849) 0 := pairCut s h eq 849 803 16908546 (by decide +kernel)
include s h eq in
private theorem c294 : Cut (present s) (2^802 ||| 2^803) 0 := pairCut s h eq 802 803 16908546 (by decide +kernel)
include s h eq in
private theorem c295 : Cut (present s) (2^803 ||| 2^1559) 0 := pairCut s h eq 1559 803 424025408 (by decide +kernel)
include s h eq in
private theorem c296 : Cut (present s) (2^803 ||| 2^1571) 0 := pairCut s h eq 1571 803 201333856 (by decide +kernel)
include s h eq in
private theorem c297 : Cut (present s) (2^803 ||| 2^1577) 0 := pairCut s h eq 1577 803 67639618 (by decide +kernel)
include s h eq in
private theorem c298 : Cut (present s) (2^803 ||| 2^1583) 0 := pairCut s h eq 1583 803 67640416 (by decide +kernel)
include s h eq in
private theorem c299 : Cut (present s) (2^803 ||| 2^1595) 0 := pairCut s h eq 1595 803 336795184 (by decide +kernel)
include s h eq in
private theorem c300 : Cut (present s) (2^803 ||| 2^850) 0 := pairCut s h eq 850 803 16908546 (by decide +kernel)
include s h eq in
private theorem c301 : Cut (present s) (2^803 ||| 2^874) 0 := pairCut s h eq 874 803 16908546 (by decide +kernel)
include s h eq in
private theorem c302 : Cut (present s) (2^803 ||| 2^1605) 0 := pairCut s h eq 1605 803 424023600 (by decide +kernel)
include s h eq in
private theorem c303 : Cut (present s) (2^803 ||| 2^832 ||| 2^843) 0 := manyCut s h eq {803,832,843} {0} {1} 0 (by decide +kernel)
include s h eq in
private theorem c304 : Cut (present s) (2^490 ||| 2^880) 0 := pairCut s h eq 880 490 69211460 (by decide +kernel)
include s h eq in
private theorem c305 : Cut (present s) (2^803 ||| 2^895) 0 := pairCut s h eq 895 803 16908546 (by decide +kernel)
include s h eq in
private theorem c306 : Cut (present s) (2^803 ||| 2^925) 0 := pairCut s h eq 925 803 83891760 (by decide +kernel)
include s h eq in
private theorem c307 : Cut (present s) (2^605 ||| 2^850) 0 := pairCut s h eq 850 605 75502642 (by decide +kernel)
include s h eq in
private theorem c308 : Cut (present s) (2^605 ||| 2^874) 0 := pairCut s h eq 874 605 341907596 (by decide +kernel)
include s h eq in
private theorem c309 : Cut (present s) (2^629 ||| 2^851) 0 := pairCut s h eq 851 629 75504786 (by decide +kernel)
include s h eq in
private theorem c310 : Cut (present s) (2^629 ||| 2^857) 0 := pairCut s h eq 857 629 75502636 (by decide +kernel)
include s h eq in
private theorem c311 : Cut (present s) (2^447 ||| 2^629) 0 := pairCut s h eq 447 629 9437328 (by decide +kernel)
include s h eq in
private theorem c312 : Cut (present s) (2^627 ||| 2^629) 0 := pairCut s h eq 627 629 9437328 (by decide +kernel)
include s h eq in
private theorem c313 : Cut (present s) (2^629 ||| 2^651) 0 := pairCut s h eq 651 629 9437328 (by decide +kernel)
include s h eq in
private theorem c314 : Cut (present s) (2^857 ||| 2^1569) 0 := pairCut s h eq 857 1569 439883076 (by decide +kernel)
include s h eq in
private theorem c315 : Cut (present s) (2^1569 ||| 2^1570) 0 := pairCut s h eq 1570 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c316 : Cut (present s) (2^808 ||| 2^1569) 0 := pairCut s h eq 808 1569 336401732 (by decide +kernel)
include s h eq in
private theorem c317 : Cut (present s) (2^826 ||| 2^1569) 0 := pairCut s h eq 826 1569 67246632 (by decide +kernel)
include s h eq in
private theorem c318 : Cut (present s) (2^1569 ||| 2^1571) 0 := pairCut s h eq 1571 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c319 : Cut (present s) (2^1569 ||| 2^1577) 0 := pairCut s h eq 1577 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c320 : Cut (present s) (2^803 ||| 2^1606) 0 := pairCut s h eq 1606 803 424023600 (by decide +kernel)
include s h eq in
private theorem c321 : Cut (present s) (2^880 ||| 2^1569) 0 := pairCut s h eq 880 1569 471930180 (by decide +kernel)
include s h eq in
private theorem c322 : Cut (present s) (2^495 ||| 2^1606) 0 := pairCut s h eq 1606 495 75502674 (by decide +kernel)
include s h eq in
private theorem c323 : Cut (present s) (2^1557 ||| 2^1558) 0 := pairCut s h eq 1558 1557 393222 (by decide +kernel)
include s h eq in
private theorem c324 : Cut (present s) (2^1557 ||| 2^1582) 0 := pairCut s h eq 1582 1557 393222 (by decide +kernel)
include s h eq in
private theorem c325 : Cut (present s) (2^1557 ||| 2^1606) 0 := pairCut s h eq 1606 1557 393222 (by decide +kernel)
include s h eq in
private theorem c326 : Cut (present s) (2^629 ||| 2^880) 0 := pairCut s h eq 880 629 341907602 (by decide +kernel)
include s h eq in
private theorem c327 : Cut (present s) (2^490 ||| 2^874) 0 := pairCut s h eq 874 490 69211171 (by decide +kernel)
include s h eq in
private theorem c328 : Cut (present s) (2^849 ||| 2^1569) 0 := pairCut s h eq 849 1569 67247200 (by decide +kernel)
include s h eq in
private theorem c329 : Cut (present s) (2^855 ||| 2^1569) 0 := pairCut s h eq 855 1569 439883076 (by decide +kernel)
include s h eq in
private theorem c330 : Cut (present s) (2^603 ||| 2^1606) 0 := pairCut s h eq 1606 603 71308818 (by decide +kernel)
include s h eq in
private theorem c331 : Cut (present s) (2^496 ||| 2^1582) 0 := pairCut s h eq 1582 496 75504780 (by decide +kernel)
include s h eq in
private theorem c332 : Cut (present s) (2^496 ||| 2^826) 0 := pairCut s h eq 826 496 471929874 (by decide +kernel)
include s h eq in
private theorem c333 : Cut (present s) (2^496 ||| 2^849) 0 := pairCut s h eq 849 496 69211410 (by decide +kernel)
include s h eq in
private theorem c334 : Cut (present s) (2^491 ||| 2^851) 0 := pairCut s h eq 851 491 67247250 (by decide +kernel)
include s h eq in
private theorem c335 : Cut (present s) (2^491 ||| 2^857) 0 := pairCut s h eq 857 491 69211404 (by decide +kernel)
include s h eq in
private theorem c336 : Cut (present s) (2^803 ||| 2^1760) 0 := pairCut s h eq 1760 803 356654402 (by decide +kernel)
include s h eq in
private theorem c337 : Cut (present s) (2^803 ||| 2^1781) 0 := pairCut s h eq 1781 803 474027568 (by decide +kernel)
include s h eq in
private theorem c338 : Cut (present s) (2^491 ||| 2^880) 0 := pairCut s h eq 880 491 69211460 (by decide +kernel)
include s h eq in
private theorem c339 : Cut (present s) (2^808 ||| 2^1599) 0 := pairCut s h eq 808 1599 67377712 (by decide +kernel)
include s h eq in
private theorem c340 : Cut (present s) (2^605 ||| 2^1605) 0 := pairCut s h eq 1605 605 71308818 (by decide +kernel)
include s h eq in
private theorem c341 : Cut (present s) (2^496 ||| 2^880) 0 := pairCut s h eq 880 496 69211173 (by decide +kernel)
include s h eq in
private theorem c342 : Cut (present s) (2^849 ||| 2^1599) 0 := pairCut s h eq 849 1599 439883074 (by decide +kernel)
include s h eq in
private theorem c343 : Cut (present s) (2^855 ||| 2^1599) 0 := pairCut s h eq 855 1599 67378272 (by decide +kernel)
include s h eq in
private theorem c344 : Cut (present s) (2^496 ||| 2^874) 0 := pairCut s h eq 874 496 69211458 (by decide +kernel)
include s h eq in
private theorem c345 : Cut (present s) (2^604 ||| 2^605) 0 := pairCut s h eq 605 604 8913032 (by decide +kernel)
include s h eq in
private theorem c346 : Cut (present s) (2^604 ||| 2^1582) 0 := pairCut s h eq 1582 604 67640460 (by decide +kernel)
include s h eq in
private theorem c347 : Cut (present s) (2^604 ||| 2^1600) 0 := pairCut s h eq 1600 604 474027568 (by decide +kernel)
include s h eq in
private theorem c348 : Cut (present s) (2^604 ||| 2^1606) 0 := pairCut s h eq 1606 604 71308818 (by decide +kernel)
include s h eq in
private theorem c349 : Cut (present s) (2^1558 ||| 2^1581) 0 := pairCut s h eq 1581 1558 393222 (by decide +kernel)
include s h eq in
private theorem c350 : Cut (present s) (2^1558 ||| 2^1605) 0 := pairCut s h eq 1605 1558 393222 (by decide +kernel)
include s h eq in
private theorem c351 : Cut (present s) (2^1558 ||| 2^1559) 0 := pairCut s h eq 1559 1558 393222 (by decide +kernel)
include s h eq in
private theorem c352 : Cut (present s) (2^1558 ||| 2^1569 ||| 2^1595) 0 := manyCut s h eq {1558,1569,1595} {0} {2} 0 (by decide +kernel)
include s h eq in
private theorem c353 : Cut (present s) (2^1558 ||| 2^1569 ||| 2^1601) 0 := manyCut s h eq {1558,1569,1601} {0} {2} 0 (by decide +kernel)
include s h eq in
private theorem c354 : Cut (present s) (2^1558 ||| 2^1607) 0 := pairCut s h eq 1607 1558 393222 (by decide +kernel)
include s h eq in
private theorem c355 : Cut (present s) (2^1569 ||| 2^1757) 0 := pairCut s h eq 1757 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c356 : Cut (present s) (2^1569 ||| 2^1760) 0 := pairCut s h eq 1760 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c357 : Cut (present s) (2^604 ||| 2^1781) 0 := pairCut s h eq 1781 604 71308848 (by decide +kernel)
include s h eq in
private theorem c358 : Cut (present s) (2^1569 ||| 2^1790) 0 := pairCut s h eq 1790 1569 100668740 (by decide +kernel)
include s h eq in
private theorem c359 : Cut (present s) (2^1558 ||| 2^1583) 0 := pairCut s h eq 1583 1558 393222 (by decide +kernel)
include s h eq in
private theorem c360 : Cut (present s) (2^1599 ||| 2^1601) 0 := pairCut s h eq 1601 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c361 : Cut (present s) (2^1599 ||| 2^1790) 0 := pairCut s h eq 1790 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c362 : Cut (present s) (2^1570 ||| 2^1581) 0 := pairCut s h eq 1581 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c363 : Cut (present s) (2^802 ||| 2^1570) 0 := pairCut s h eq 802 1570 201333856 (by decide +kernel)
include s h eq in
private theorem c364 : Cut (present s) (2^808 ||| 2^1570) 0 := pairCut s h eq 808 1570 336401732 (by decide +kernel)
include s h eq in
private theorem c365 : Cut (present s) (2^826 ||| 2^1570) 0 := pairCut s h eq 826 1570 67246632 (by decide +kernel)
include s h eq in
private theorem c366 : Cut (present s) (2^844 ||| 2^1570) 0 := pairCut s h eq 844 1570 439885344 (by decide +kernel)
include s h eq in
private theorem c367 : Cut (present s) (2^850 ||| 2^1570) 0 := pairCut s h eq 850 1570 67247200 (by decide +kernel)
include s h eq in
private theorem c368 : Cut (present s) (2^880 ||| 2^1570) 0 := pairCut s h eq 880 1570 471930180 (by decide +kernel)
include s h eq in
private theorem c369 : Cut (present s) (2^895 ||| 2^1570) 0 := pairCut s h eq 895 1570 371727912 (by decide +kernel)
include s h eq in
private theorem c370 : Cut (present s) (2^1570 ||| 2^1571) 0 := pairCut s h eq 1571 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c371 : Cut (present s) (2^1570 ||| 2^1577) 0 := pairCut s h eq 1577 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c372 : Cut (present s) (2^1570 ||| 2^1583) 0 := pairCut s h eq 1583 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c373 : Cut (present s) (2^855 ||| 2^1570) 0 := pairCut s h eq 855 1570 439883076 (by decide +kernel)
include s h eq in
private theorem c374 : Cut (present s) (2^1570 ||| 2^1757) 0 := pairCut s h eq 1757 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c375 : Cut (present s) (2^1570 ||| 2^1760) 0 := pairCut s h eq 1760 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c376 : Cut (present s) (2^1570 ||| 2^1790) 0 := pairCut s h eq 1790 1570 100668740 (by decide +kernel)
include s h eq in
private theorem c377 : Cut (present s) (2^628 ||| 2^1582) 0 := pairCut s h eq 1582 628 71308812 (by decide +kernel)
include s h eq in
private theorem c378 : Cut (present s) (2^628 ||| 2^1606) 0 := pairCut s h eq 1606 628 68164754 (by decide +kernel)
include s h eq in
private theorem c379 : Cut (present s) (2^628 ||| 2^1781) 0 := pairCut s h eq 1781 628 71308369 (by decide +kernel)
include s h eq in
private theorem c380 : Cut (present s) (2^628 ||| 2^1757) 0 := pairCut s h eq 1757 628 71308840 (by decide +kernel)
include s h eq in
private theorem c381 : Cut (present s) (2^808 ||| 2^1600) 0 := pairCut s h eq 808 1600 67377712 (by decide +kernel)
include s h eq in
private theorem c382 : Cut (present s) (2^826 ||| 2^1600) 0 := pairCut s h eq 826 1600 336794946 (by decide +kernel)
include s h eq in
private theorem c383 : Cut (present s) (2^832 ||| 2^1600) 0 := pairCut s h eq 832 1600 201333856 (by decide +kernel)
include s h eq in
private theorem c384 : Cut (present s) (2^844 ||| 2^1600) 0 := pairCut s h eq 844 1600 439885344 (by decide +kernel)
include s h eq in
private theorem c385 : Cut (present s) (2^856 ||| 2^1600) 0 := pairCut s h eq 856 1600 67378272 (by decide +kernel)
include s h eq in
private theorem c386 : Cut (present s) (2^874 ||| 2^1600) 0 := pairCut s h eq 874 1600 471930178 (by decide +kernel)
include s h eq in
private theorem c387 : Cut (present s) (2^628 ||| 2^880) 0 := pairCut s h eq 880 628 341907602 (by decide +kernel)
include s h eq in
private theorem c388 : Cut (present s) (2^849 ||| 2^1600) 0 := pairCut s h eq 849 1600 439883074 (by decide +kernel)
include s h eq in
private theorem c389 : Cut (present s) (2^1595 ||| 2^1600) 0 := pairCut s h eq 1595 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c390 : Cut (present s) (2^1600 ||| 2^1601) 0 := pairCut s h eq 1601 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c391 : Cut (present s) (2^1600 ||| 2^1760) 0 := pairCut s h eq 1760 1600 100668738 (by decide +kernel)
include s h eq in
private theorem c392 : Cut (present s) (2^1600 ||| 2^1781) 0 := pairCut s h eq 1781 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c393 : Cut (present s) (2^1600 ||| 2^1790) 0 := pairCut s h eq 1790 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c394 : Cut (present s) (2^1600 ||| 2^1607) 0 := pairCut s h eq 1607 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c395 : Cut (present s) (2^845) (2^855 ||| 2^831 ||| 2^801) := propagate (add 1032 (c135 s h eq) (add 1419 (c151 s h eq) (add 1035 (c138 s h eq) (add 915 (c103 s h eq) (add 807 (c83 s h eq) (add 936 (c109 s h eq) (add 1323 (c150 s h eq) (add 939 (c112 s h eq) (add 825 (c87 s h eq) (add 846 (c91 s h eq) (add 1011 (c128 s h eq) (add 852 (c94 s h eq) (add 987 (c121 s h eq) (add 891 (c97 s h eq) (add 843 (c271 s h eq) (add 849 (c272 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c396 : Cut (present s) (2^845) (2^831 ||| 2^801) := propagate (add 855 (c273 s h eq) (add 0 (c395 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c397 : Cut (present s) (2^1557 ||| 2^1790) 0 := propagate (add 1576 (c155 s h eq) (add 1579 (c157 s h eq) (add 2350 (c226 s h eq) (add 1594 (c160 s h eq) (add 2374 (c227 s h eq) (add 1603 (c162 s h eq) (add 1750 (c205 s h eq) (add 1747 (c202 s h eq) (add 1738 (c196 s h eq) (add 1744 (c199 s h eq) (add 1654 (c179 s h eq) (add 1651 (c176 s h eq) (add 1642 (c170 s h eq) (add 1648 (c173 s h eq) (add 1600 (c393 s h eq) (add 1570 (c376 s h eq) (add 1558 (c323 s h eq) (add 1582 (c324 s h eq) (add 1606 (c325 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c398 : Cut (present s) (2^1558 ||| 2^1790) 0 := propagate (add 1575 (c154 s h eq) (add 1578 (c156 s h eq) (add 1593 (c159 s h eq) (add 2133 (c223 s h eq) (add 1602 (c161 s h eq) (add 2037 (c222 s h eq) (add 1737 (c195 s h eq) (add 1743 (c198 s h eq) (add 1746 (c201 s h eq) (add 1749 (c204 s h eq) (add 1653 (c178 s h eq) (add 1641 (c169 s h eq) (add 1647 (c172 s h eq) (add 1650 (c175 s h eq) (add 1557 (c397 s h eq) (add 1599 (c361 s h eq) (add 1569 (c358 s h eq) (add 1581 (c349 s h eq) (add 1605 (c350 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c399 : Cut (present s) (2^490 ||| 2^833 ||| 2^843) 0 := propagate (add 1024 (c134 s h eq) (add 898 (c100 s h eq) (add 901 (c101 s h eq) (add 904 (c102 s h eq) (add 1033 (c136 s h eq) (add 1036 (c139 s h eq) (add 1039 (c141 s h eq) (add 1042 (c142 s h eq) (add 916 (c104 s h eq) (add 1045 (c143 s h eq) (add 790 (c82 s h eq) (add 919 (c106 s h eq) (add 1048 (c144 s h eq) (add 922 (c107 s h eq) (add 928 (c108 s h eq) (add 1060 (c145 s h eq) (add 937 (c110 s h eq) (add 811 (c85 s h eq) (add 940 (c113 s h eq) (add 2350 (c226 s h eq) (add 814 (c86 s h eq) (add 943 (c115 s h eq) (add 946 (c116 s h eq) (add 949 (c117 s h eq) (add 952 (c118 s h eq) (add 1081 (c146 s h eq) (add 1468 (c152 s h eq) (add 1084 (c147 s h eq) (add 835 (c89 s h eq) (add 2374 (c227 s h eq) (add 838 (c90 s h eq) (add 970 (c119 s h eq) (add 847 (c92 s h eq) (add 976 (c120 s h eq) (add 1105 (c148 s h eq) (add 1492 (c153 s h eq) (add 1108 (c149 s h eq) (add 853 (c95 s h eq) (add 988 (c122 s h eq) (add 991 (c124 s h eq) (add 994 (c125 s h eq) (add 997 (c126 s h eq) (add 1000 (c127 s h eq) (add 1021 (c133 s h eq) (add 1012 (c129 s h eq) (add 1015 (c131 s h eq) (add 1018 (c132 s h eq) (add 892 (c98 s h eq) (add 925 (c270 s h eq) (add 895 (c269 s h eq) (add 856 (c257 s h eq) (add 832 (c244 s h eq) (add 874 (c327 s h eq) (add 880 (c304 s h eq) (add 826 (c236 s h eq) (add 808 (c235 s h eq) (add 844 (c266 s h eq) (add 850 (c267 s h eq) (add 802 (c265 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c400 : Cut (present s) (2^490 ||| 2^629 ||| 2^1606) 0 := propagate (add 513 (c18 s h eq) (add 516 (c19 s h eq) (add 519 (c20 s h eq) (add 648 (c46 s h eq) (add 1419 (c151 s h eq) (add 531 (c21 s h eq) (add 405 (c9 s h eq) (add 534 (c24 s h eq) (add 537 (c25 s h eq) (add 540 (c26 s h eq) (add 543 (c27 s h eq) (add 675 (c47 s h eq) (add 678 (c50 s h eq) (add 423 (c10 s h eq) (add 552 (c28 s h eq) (add 681 (c53 s h eq) (add 1323 (c150 s h eq) (add 555 (c29 s h eq) (add 684 (c56 s h eq) (add 687 (c59 s h eq) (add 696 (c62 s h eq) (add 441 (c11 s h eq) (add 699 (c65 s h eq) (add 702 (c68 s h eq) (add 705 (c69 s h eq) (add 708 (c70 s h eq) (add 711 (c71 s h eq) (add 585 (c30 s h eq) (add 459 (c12 s h eq) (add 591 (c33 s h eq) (add 720 (c72 s h eq) (add 594 (c36 s h eq) (add 723 (c75 s h eq) (add 2133 (c223 s h eq) (add 597 (c37 s h eq) (add 726 (c78 s h eq) (add 729 (c79 s h eq) (add 732 (c80 s h eq) (add 606 (c38 s h eq) (add 735 (c81 s h eq) (add 609 (c39 s h eq) (add 612 (c40 s h eq) (add 615 (c41 s h eq) (add 498 (c13 s h eq) (add 2037 (c222 s h eq) (add 639 (c45 s h eq) (add 636 (c44 s h eq) (add 630 (c42 s h eq) (add 633 (c43 s h eq) (add 507 (c14 s h eq) (add 510 (c17 s h eq) (add 501 (c234 s h eq) (add 489 (c233 s h eq) (add 417 (c232 s h eq) (add 603 (c330 s h eq) (add 495 (c322 s h eq) (add 447 (c311 s h eq) (add 627 (c312 s h eq) (add 651 (c313 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c401 : Cut (present s) (2^490 ||| 2^1605) (2^803 ||| 2^801 ||| 2^629) := propagate (add 533 (c23 s h eq) (add 677 (c49 s h eq) (add 680 (c52 s h eq) (add 2219 (c224 s h eq) (add 683 (c55 s h eq) (add 686 (c58 s h eq) (add 2225 (c225 s h eq) (add 689 (c61 s h eq) (add 698 (c64 s h eq) (add 701 (c67 s h eq) (add 587 (c32 s h eq) (add 593 (c35 s h eq) (add 722 (c74 s h eq) (add 725 (c77 s h eq) (add 509 (c16 s h eq) (add 1032 (c135 s h eq) (add 1419 (c151 s h eq) (add 1035 (c138 s h eq) (add 915 (c103 s h eq) (add 807 (c83 s h eq) (add 936 (c109 s h eq) (add 1323 (c150 s h eq) (add 939 (c112 s h eq) (add 825 (c87 s h eq) (add 846 (c91 s h eq) (add 1011 (c128 s h eq) (add 852 (c94 s h eq) (add 987 (c121 s h eq) (add 891 (c97 s h eq) (add 1034 (c137 s h eq) (add 1037 (c140 s h eq) (add 917 (c105 s h eq) (add 809 (c84 s h eq) (add 938 (c111 s h eq) (add 941 (c114 s h eq) (add 827 (c88 s h eq) (add 848 (c93 s h eq) (add 2387 (c228 s h eq) (add 2393 (c229 s h eq) (add 854 (c96 s h eq) (add 1013 (c130 s h eq) (add 989 (c123 s h eq) (add 893 (c99 s h eq) (add 855 (c238 s h eq) (add 491 (c230 s h eq) (add 831 (c281 s h eq) (add 605 (c340 s h eq) (add 845 (c396 s h eq) (add 497 (c2 s h) (add 849 (c237 s h eq) (add 851 (c239 s h eq) (add 843 (c3 s h) (add 833 (c399 s h eq) (add 857 (c240 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c402 : Cut (present s) (2^497) (2^845 ||| 2^833 ||| 2^803) := propagate (add 1034 (c137 s h eq) (add 1037 (c140 s h eq) (add 917 (c105 s h eq) (add 809 (c84 s h eq) (add 938 (c111 s h eq) (add 941 (c114 s h eq) (add 827 (c88 s h eq) (add 848 (c93 s h eq) (add 2387 (c228 s h eq) (add 2393 (c229 s h eq) (add 854 (c96 s h eq) (add 1013 (c130 s h eq) (add 989 (c123 s h eq) (add 893 (c99 s h eq) (add 851 (c239 s h eq) (add 857 (c240 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c403 : Cut (present s) (2^851) (2^605 ||| 2^497) := propagate (add 533 (c23 s h eq) (add 677 (c49 s h eq) (add 680 (c52 s h eq) (add 2219 (c224 s h eq) (add 683 (c55 s h eq) (add 686 (c58 s h eq) (add 2225 (c225 s h eq) (add 689 (c61 s h eq) (add 698 (c64 s h eq) (add 701 (c67 s h eq) (add 587 (c32 s h eq) (add 593 (c35 s h eq) (add 722 (c74 s h eq) (add 725 (c77 s h eq) (add 509 (c16 s h eq) (add 629 (c309 s h eq) (add 491 (c334 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c404 : Cut (present s) (2^857) (2^605 ||| 2^497) := propagate (add 533 (c23 s h eq) (add 677 (c49 s h eq) (add 680 (c52 s h eq) (add 2219 (c224 s h eq) (add 683 (c55 s h eq) (add 686 (c58 s h eq) (add 2225 (c225 s h eq) (add 689 (c61 s h eq) (add 698 (c64 s h eq) (add 701 (c67 s h eq) (add 587 (c32 s h eq) (add 593 (c35 s h eq) (add 722 (c74 s h eq) (add 725 (c77 s h eq) (add 509 (c16 s h eq) (add 629 (c310 s h eq) (add 491 (c335 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c405 : Cut (present s) (2^1582) (2^604) := propagate (add 532 (c22 s h eq) (add 676 (c48 s h eq) (add 679 (c51 s h eq) (add 682 (c54 s h eq) (add 685 (c57 s h eq) (add 688 (c60 s h eq) (add 697 (c63 s h eq) (add 1468 (c152 s h eq) (add 700 (c66 s h eq) (add 586 (c31 s h eq) (add 592 (c34 s h eq) (add 721 (c73 s h eq) (add 1492 (c153 s h eq) (add 724 (c76 s h eq) (add 508 (c15 s h eq) (add 490 (c231 s h eq) (add 496 (c331 s h eq) (add 628 (c377 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c406 : Cut (present s) (2^490 ||| 2^1605 ||| 2^1606) (2^801) := propagate (add 803 (c302 s h eq) (add 629 (c400 s h eq) (add 0 (c401 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c407 : Cut (present s) (2^1582) 0 := propagate (add 604 (c346 s h eq) (add 0 (c405 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c408 : Cut (present s) (2^1790) (2^1606) := propagate (add 1576 (c155 s h eq) (add 1579 (c157 s h eq) (add 2350 (c226 s h eq) (add 1582 (c407 s h eq) (add 1594 (c160 s h eq) (add 2374 (c227 s h eq) (add 1603 (c162 s h eq) (add 1750 (c205 s h eq) (add 1747 (c202 s h eq) (add 1738 (c196 s h eq) (add 1744 (c199 s h eq) (add 1654 (c179 s h eq) (add 1651 (c176 s h eq) (add 1642 (c170 s h eq) (add 1648 (c173 s h eq) (add 1570 (c376 s h eq) (add 1600 (c393 s h eq) (add 1558 (c398 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c409 : Cut (present s) (2^1558 ||| 2^1601) 0 := propagate (add 1575 (c154 s h eq) (add 1578 (c156 s h eq) (add 1593 (c159 s h eq) (add 2133 (c223 s h eq) (add 1602 (c161 s h eq) (add 2037 (c222 s h eq) (add 1737 (c195 s h eq) (add 1743 (c198 s h eq) (add 1746 (c201 s h eq) (add 1749 (c204 s h eq) (add 1653 (c178 s h eq) (add 1641 (c169 s h eq) (add 1647 (c172 s h eq) (add 1650 (c175 s h eq) (add 1605 (c350 s h eq) (add 1581 (c349 s h eq) (add 1557 (c323 s h eq) (add 1569 (c353 s h eq) (add 1599 (c360 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c410 : Cut (present s) (2^803 ||| 2^1558) (2^1790 ||| 2^801) := propagate (add 1664 (c182 s h eq) (add 1793 (c214 s h eq) (add 1667 (c183 s h eq) (add 1796 (c215 s h eq) (add 1670 (c184 s h eq) (add 1799 (c216 s h eq) (add 1673 (c185 s h eq) (add 1676 (c186 s h eq) (add 1679 (c187 s h eq) (add 1685 (c188 s h eq) (add 1688 (c189 s h eq) (add 1691 (c190 s h eq) (add 1694 (c191 s h eq) (add 1697 (c192 s h eq) (add 1700 (c193 s h eq) (add 1829 (c217 s h eq) (add 1703 (c194 s h eq) (add 1832 (c218 s h eq) (add 2219 (c224 s h eq) (add 1835 (c219 s h eq) (add 1580 (c158 s h eq) (add 1838 (c220 s h eq) (add 2225 (c225 s h eq) (add 1841 (c221 s h eq) (add 1604 (c163 s h eq) (add 1739 (c197 s h eq) (add 1613 (c164 s h eq) (add 1616 (c165 s h eq) (add 1745 (c200 s h eq) (add 2387 (c228 s h eq) (add 1619 (c166 s h eq) (add 1748 (c203 s h eq) (add 1622 (c167 s h eq) (add 1751 (c206 s h eq) (add 2393 (c229 s h eq) (add 1625 (c168 s h eq) (add 1763 (c207 s h eq) (add 1766 (c208 s h eq) (add 1769 (c209 s h eq) (add 1643 (c171 s h eq) (add 1772 (c210 s h eq) (add 1775 (c211 s h eq) (add 1649 (c174 s h eq) (add 1652 (c177 s h eq) (add 1787 (c213 s h eq) (add 1655 (c180 s h eq) (add 1784 (c212 s h eq) (add 1661 (c181 s h eq) (add 1575 (c154 s h eq) (add 1578 (c156 s h eq) (add 1593 (c159 s h eq) (add 2133 (c223 s h eq) (add 1602 (c161 s h eq) (add 2037 (c222 s h eq) (add 1737 (c195 s h eq) (add 1743 (c198 s h eq) (add 1746 (c201 s h eq) (add 1749 (c204 s h eq) (add 1653 (c178 s h eq) (add 1641 (c169 s h eq) (add 1647 (c172 s h eq) (add 1650 (c175 s h eq) (add 1032 (c135 s h eq) (add 1419 (c151 s h eq) (add 1035 (c138 s h eq) (add 915 (c103 s h eq) (add 807 (c83 s h eq) (add 936 (c109 s h eq) (add 1323 (c150 s h eq) (add 939 (c112 s h eq) (add 825 (c87 s h eq) (add 846 (c91 s h eq) (add 1011 (c128 s h eq) (add 852 (c94 s h eq) (add 987 (c121 s h eq) (add 891 (c97 s h eq) (add 1601 (c409 s h eq) (add 1583 (c359 s h eq) (add 1607 (c354 s h eq) (add 1559 (c351 s h eq) (add 1605 (c350 s h eq) (add 1581 (c349 s h eq) (add 1557 (c323 s h eq) (add 849 (c293 s h eq) (add 1571 (c296 s h eq) (add 1577 (c297 s h eq) (add 1595 (c299 s h eq) (add 1760 (c336 s h eq) (add 1781 (c337 s h eq) (add 1757 (c8 s h) (add 1569 (c355 s h eq) (add 1599 (c6 s h) (add 843 (c264 s h eq) (add 831 (c280 s h eq) (add 855 (c343 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c411 : Cut (present s) (2^1599) (2^801) := propagate (add 1032 (c135 s h eq) (add 1419 (c151 s h eq) (add 1035 (c138 s h eq) (add 915 (c103 s h eq) (add 807 (c83 s h eq) (add 936 (c109 s h eq) (add 1323 (c150 s h eq) (add 939 (c112 s h eq) (add 825 (c87 s h eq) (add 846 (c91 s h eq) (add 1011 (c128 s h eq) (add 852 (c94 s h eq) (add 987 (c121 s h eq) (add 891 (c97 s h eq) (add 843 (c264 s h eq) (add 831 (c280 s h eq) (add 849 (c342 s h eq) (add 855 (c343 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c412 : Cut (present s) (2^605 ||| 2^831) (2^880 ||| 2^857 ||| 2^826 ||| 2^808 ||| 2^803) := propagate (add 1034 (c137 s h eq) (add 1037 (c140 s h eq) (add 917 (c105 s h eq) (add 809 (c84 s h eq) (add 938 (c111 s h eq) (add 941 (c114 s h eq) (add 827 (c88 s h eq) (add 848 (c93 s h eq) (add 2387 (c228 s h eq) (add 2393 (c229 s h eq) (add 854 (c96 s h eq) (add 1013 (c130 s h eq) (add 989 (c123 s h eq) (add 893 (c99 s h eq) (add 1024 (c134 s h eq) (add 898 (c100 s h eq) (add 901 (c101 s h eq) (add 904 (c102 s h eq) (add 1033 (c136 s h eq) (add 1036 (c139 s h eq) (add 1039 (c141 s h eq) (add 1042 (c142 s h eq) (add 916 (c104 s h eq) (add 1045 (c143 s h eq) (add 790 (c82 s h eq) (add 919 (c106 s h eq) (add 1048 (c144 s h eq) (add 922 (c107 s h eq) (add 928 (c108 s h eq) (add 1060 (c145 s h eq) (add 937 (c110 s h eq) (add 811 (c85 s h eq) (add 940 (c113 s h eq) (add 2350 (c226 s h eq) (add 814 (c86 s h eq) (add 943 (c115 s h eq) (add 946 (c116 s h eq) (add 949 (c117 s h eq) (add 952 (c118 s h eq) (add 1081 (c146 s h eq) (add 1468 (c152 s h eq) (add 1084 (c147 s h eq) (add 835 (c89 s h eq) (add 2374 (c227 s h eq) (add 838 (c90 s h eq) (add 970 (c119 s h eq) (add 847 (c92 s h eq) (add 976 (c120 s h eq) (add 1105 (c148 s h eq) (add 1492 (c153 s h eq) (add 1108 (c149 s h eq) (add 853 (c95 s h eq) (add 988 (c122 s h eq) (add 991 (c124 s h eq) (add 994 (c125 s h eq) (add 997 (c126 s h eq) (add 1000 (c127 s h eq) (add 1021 (c133 s h eq) (add 1012 (c129 s h eq) (add 1015 (c131 s h eq) (add 1018 (c132 s h eq) (add 892 (c98 s h eq) (add 925 (c289 s h eq) (add 895 (c288 s h eq) (add 856 (c286 s h eq) (add 832 (c284 s h eq) (add 833 (c241 s h eq) (add 851 (c290 s h eq) (add 850 (c307 s h eq) (add 874 (c308 s h eq) (add 845 (c5 s h) (add 844 (c275 s h eq) (add 802 (c282 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c413 : Cut (present s) (2^874 ||| 2^1781) 0 := propagate (add 532 (c22 s h eq) (add 676 (c48 s h eq) (add 679 (c51 s h eq) (add 682 (c54 s h eq) (add 685 (c57 s h eq) (add 688 (c60 s h eq) (add 697 (c63 s h eq) (add 1468 (c152 s h eq) (add 700 (c66 s h eq) (add 586 (c31 s h eq) (add 592 (c34 s h eq) (add 721 (c73 s h eq) (add 1492 (c153 s h eq) (add 724 (c76 s h eq) (add 508 (c15 s h eq) (add 628 (c379 s h eq) (add 604 (c357 s h eq) (add 490 (c327 s h eq) (add 496 (c344 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c414 : Cut (present s) 0 (2^857 ||| 2^845 ||| 2^833 ||| 2^803 ||| 2^605) := propagate (add 1034 (c137 s h eq) (add 1037 (c140 s h eq) (add 917 (c105 s h eq) (add 809 (c84 s h eq) (add 938 (c111 s h eq) (add 941 (c114 s h eq) (add 827 (c88 s h eq) (add 848 (c93 s h eq) (add 2387 (c228 s h eq) (add 2393 (c229 s h eq) (add 854 (c96 s h eq) (add 1013 (c130 s h eq) (add 989 (c123 s h eq) (add 893 (c99 s h eq) (add 851 (c5 s h) (add 497 (c402 s h eq) (add 0 (c403 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c415 : Cut (present s) (2^1558) (2^1790 ||| 2^801) := propagate (add 1575 (c154 s h eq) (add 1578 (c156 s h eq) (add 1593 (c159 s h eq) (add 2133 (c223 s h eq) (add 1602 (c161 s h eq) (add 2037 (c222 s h eq) (add 1737 (c195 s h eq) (add 1743 (c198 s h eq) (add 1746 (c201 s h eq) (add 1749 (c204 s h eq) (add 1653 (c178 s h eq) (add 1641 (c169 s h eq) (add 1647 (c172 s h eq) (add 1650 (c175 s h eq) (add 1032 (c135 s h eq) (add 1419 (c151 s h eq) (add 1035 (c138 s h eq) (add 915 (c103 s h eq) (add 807 (c83 s h eq) (add 936 (c109 s h eq) (add 1323 (c150 s h eq) (add 939 (c112 s h eq) (add 825 (c87 s h eq) (add 846 (c91 s h eq) (add 1011 (c128 s h eq) (add 852 (c94 s h eq) (add 987 (c121 s h eq) (add 891 (c97 s h eq) (add 1664 (c182 s h eq) (add 1793 (c214 s h eq) (add 1667 (c183 s h eq) (add 1796 (c215 s h eq) (add 1670 (c184 s h eq) (add 1799 (c216 s h eq) (add 1673 (c185 s h eq) (add 1676 (c186 s h eq) (add 1679 (c187 s h eq) (add 1685 (c188 s h eq) (add 1688 (c189 s h eq) (add 1691 (c190 s h eq) (add 1694 (c191 s h eq) (add 1697 (c192 s h eq) (add 1700 (c193 s h eq) (add 1829 (c217 s h eq) (add 1703 (c194 s h eq) (add 1832 (c218 s h eq) (add 2219 (c224 s h eq) (add 1835 (c219 s h eq) (add 1580 (c158 s h eq) (add 1838 (c220 s h eq) (add 2225 (c225 s h eq) (add 1841 (c221 s h eq) (add 1604 (c163 s h eq) (add 1739 (c197 s h eq) (add 1613 (c164 s h eq) (add 1616 (c165 s h eq) (add 1745 (c200 s h eq) (add 2387 (c228 s h eq) (add 1619 (c166 s h eq) (add 1748 (c203 s h eq) (add 1622 (c167 s h eq) (add 1751 (c206 s h eq) (add 2393 (c229 s h eq) (add 1625 (c168 s h eq) (add 1763 (c207 s h eq) (add 1766 (c208 s h eq) (add 1769 (c209 s h eq) (add 1643 (c171 s h eq) (add 1772 (c210 s h eq) (add 1775 (c211 s h eq) (add 1649 (c174 s h eq) (add 1652 (c177 s h eq) (add 1787 (c213 s h eq) (add 1655 (c180 s h eq) (add 1784 (c212 s h eq) (add 1661 (c181 s h eq) (add 1024 (c134 s h eq) (add 898 (c100 s h eq) (add 901 (c101 s h eq) (add 904 (c102 s h eq) (add 1033 (c136 s h eq) (add 1036 (c139 s h eq) (add 1039 (c141 s h eq) (add 1042 (c142 s h eq) (add 916 (c104 s h eq) (add 1045 (c143 s h eq) (add 790 (c82 s h eq) (add 919 (c106 s h eq) (add 1048 (c144 s h eq) (add 922 (c107 s h eq) (add 928 (c108 s h eq) (add 1060 (c145 s h eq) (add 937 (c110 s h eq) (add 811 (c85 s h eq) (add 940 (c113 s h eq) (add 2350 (c226 s h eq) (add 814 (c86 s h eq) (add 943 (c115 s h eq) (add 946 (c116 s h eq) (add 949 (c117 s h eq) (add 952 (c118 s h eq) (add 1081 (c146 s h eq) (add 1468 (c152 s h eq) (add 1084 (c147 s h eq) (add 835 (c89 s h eq) (add 2374 (c227 s h eq) (add 838 (c90 s h eq) (add 970 (c119 s h eq) (add 847 (c92 s h eq) (add 976 (c120 s h eq) (add 1105 (c148 s h eq) (add 1492 (c153 s h eq) (add 1108 (c149 s h eq) (add 853 (c95 s h eq) (add 988 (c122 s h eq) (add 991 (c124 s h eq) (add 994 (c125 s h eq) (add 997 (c126 s h eq) (add 1000 (c127 s h eq) (add 1021 (c133 s h eq) (add 1012 (c129 s h eq) (add 1015 (c131 s h eq) (add 1018 (c132 s h eq) (add 892 (c98 s h eq) (add 1599 (c411 s h eq) (add 1557 (c323 s h eq) (add 1581 (c349 s h eq) (add 1605 (c350 s h eq) (add 1559 (c351 s h eq) (add 1607 (c354 s h eq) (add 1583 (c359 s h eq) (add 1601 (c409 s h eq) (add 803 (c410 s h eq) (add 1569 (c6 s h) (add 843 (c262 s h eq) (add 857 (c314 s h eq) (add 808 (c316 s h eq) (add 826 (c317 s h eq) (add 1571 (c318 s h eq) (add 1577 (c319 s h eq) (add 880 (c321 s h eq) (add 849 (c328 s h eq) (add 855 (c329 s h eq) (add 1595 (c352 s h eq) (add 1757 (c355 s h eq) (add 1760 (c356 s h eq) (add 831 (c3 s h) (add 1781 (c8 s h) (add 833 (c241 s h eq) (add 832 (c284 s h eq) (add 856 (c286 s h eq) (add 895 (c288 s h eq) (add 925 (c289 s h eq) (add 605 (c412 s h eq) (add 874 (c413 s h eq) (add 845 (c414 s h eq) (add 844 (c275 s h eq) (add 802 (c282 s h eq) (add 850 (c4 s h) (add 0 (c285 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c416 : Cut (present s) (2^831 ||| 2^1570) (2^1599) := propagate (add 1575 (c154 s h eq) (add 1578 (c156 s h eq) (add 1593 (c159 s h eq) (add 2133 (c223 s h eq) (add 1602 (c161 s h eq) (add 2037 (c222 s h eq) (add 1737 (c195 s h eq) (add 1743 (c198 s h eq) (add 1746 (c201 s h eq) (add 1749 (c204 s h eq) (add 1653 (c178 s h eq) (add 1641 (c169 s h eq) (add 1647 (c172 s h eq) (add 1650 (c175 s h eq) (add 1581 (c362 s h eq) (add 1569 (c315 s h eq) (add 1557 (c278 s h eq) (add 1605 (c281 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c417 : Cut (present s) (2^833 ||| 2^1570) (2^874) := propagate (add 1024 (c134 s h eq) (add 898 (c100 s h eq) (add 901 (c101 s h eq) (add 904 (c102 s h eq) (add 1033 (c136 s h eq) (add 1036 (c139 s h eq) (add 1039 (c141 s h eq) (add 1042 (c142 s h eq) (add 916 (c104 s h eq) (add 1045 (c143 s h eq) (add 790 (c82 s h eq) (add 919 (c106 s h eq) (add 1048 (c144 s h eq) (add 922 (c107 s h eq) (add 928 (c108 s h eq) (add 1060 (c145 s h eq) (add 937 (c110 s h eq) (add 811 (c85 s h eq) (add 940 (c113 s h eq) (add 2350 (c226 s h eq) (add 814 (c86 s h eq) (add 943 (c115 s h eq) (add 946 (c116 s h eq) (add 949 (c117 s h eq) (add 952 (c118 s h eq) (add 1081 (c146 s h eq) (add 1468 (c152 s h eq) (add 1084 (c147 s h eq) (add 835 (c89 s h eq) (add 2374 (c227 s h eq) (add 838 (c90 s h eq) (add 970 (c119 s h eq) (add 847 (c92 s h eq) (add 976 (c120 s h eq) (add 1105 (c148 s h eq) (add 1492 (c153 s h eq) (add 1108 (c149 s h eq) (add 853 (c95 s h eq) (add 988 (c122 s h eq) (add 991 (c124 s h eq) (add 994 (c125 s h eq) (add 997 (c126 s h eq) (add 1000 (c127 s h eq) (add 1021 (c133 s h eq) (add 1012 (c129 s h eq) (add 1015 (c131 s h eq) (add 1018 (c132 s h eq) (add 892 (c98 s h eq) (add 895 (c369 s h eq) (add 880 (c368 s h eq) (add 850 (c367 s h eq) (add 844 (c366 s h eq) (add 826 (c365 s h eq) (add 808 (c364 s h eq) (add 802 (c363 s h eq) (add 832 (c244 s h eq) (add 856 (c257 s h eq) (add 925 (c270 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c418 : Cut (present s) 0 (2^845 ||| 2^833 ||| 2^803 ||| 2^605) := propagate (add 497 (c402 s h eq) (add 857 (c414 s h eq) (add 0 (c404 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c419 : Cut (present s) 0 (2^845 ||| 2^833 ||| 2^803) := propagate (add 893 (c99 s h eq) (add 989 (c123 s h eq) (add 1013 (c130 s h eq) (add 854 (c96 s h eq) (add 2393 (c229 s h eq) (add 2387 (c228 s h eq) (add 848 (c93 s h eq) (add 827 (c88 s h eq) (add 941 (c114 s h eq) (add 938 (c111 s h eq) (add 809 (c84 s h eq) (add 917 (c105 s h eq) (add 1037 (c140 s h eq) (add 1034 (c137 s h eq) (add 605 (c418 s h eq) (add 851 (c290 s h eq) (add 857 (c291 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c420 : Cut (present s) (2^1570 ||| 2^1781) (2^845) := propagate (add 803 (c337 s h eq) (add 874 (c413 s h eq) (add 833 (c417 s h eq) (add 0 (c419 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c421 : Cut (present s) (2^833) (2^1790 ||| 2^1781 ||| 2^1760 ||| 2^1757 ||| 2^1583 ||| 2^1577 ||| 2^1571) := propagate (add 1664 (c182 s h eq) (add 1793 (c214 s h eq) (add 1667 (c183 s h eq) (add 1796 (c215 s h eq) (add 1670 (c184 s h eq) (add 1799 (c216 s h eq) (add 1673 (c185 s h eq) (add 1676 (c186 s h eq) (add 1679 (c187 s h eq) (add 1685 (c188 s h eq) (add 1688 (c189 s h eq) (add 1691 (c190 s h eq) (add 1694 (c191 s h eq) (add 1697 (c192 s h eq) (add 1700 (c193 s h eq) (add 1829 (c217 s h eq) (add 1703 (c194 s h eq) (add 1832 (c218 s h eq) (add 2219 (c224 s h eq) (add 1835 (c219 s h eq) (add 1580 (c158 s h eq) (add 1838 (c220 s h eq) (add 2225 (c225 s h eq) (add 1841 (c221 s h eq) (add 1604 (c163 s h eq) (add 1739 (c197 s h eq) (add 1613 (c164 s h eq) (add 1616 (c165 s h eq) (add 1745 (c200 s h eq) (add 2387 (c228 s h eq) (add 1619 (c166 s h eq) (add 1748 (c203 s h eq) (add 1622 (c167 s h eq) (add 1751 (c206 s h eq) (add 2393 (c229 s h eq) (add 1625 (c168 s h eq) (add 1763 (c207 s h eq) (add 1766 (c208 s h eq) (add 1769 (c209 s h eq) (add 1643 (c171 s h eq) (add 1772 (c210 s h eq) (add 1775 (c211 s h eq) (add 1649 (c174 s h eq) (add 1652 (c177 s h eq) (add 1787 (c213 s h eq) (add 1655 (c180 s h eq) (add 1784 (c212 s h eq) (add 1661 (c181 s h eq) (add 1559 (c245 s h eq) (add 1595 (c246 s h eq) (add 1601 (c247 s h eq) (add 1607 (c248 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c422 : Cut (present s) (2^1570) (2^1790 ||| 2^801) := propagate (add 1032 (c135 s h eq) (add 1419 (c151 s h eq) (add 1035 (c138 s h eq) (add 915 (c103 s h eq) (add 807 (c83 s h eq) (add 936 (c109 s h eq) (add 1323 (c150 s h eq) (add 939 (c112 s h eq) (add 825 (c87 s h eq) (add 846 (c91 s h eq) (add 1011 (c128 s h eq) (add 852 (c94 s h eq) (add 987 (c121 s h eq) (add 891 (c97 s h eq) (add 1024 (c134 s h eq) (add 898 (c100 s h eq) (add 901 (c101 s h eq) (add 904 (c102 s h eq) (add 1033 (c136 s h eq) (add 1036 (c139 s h eq) (add 1039 (c141 s h eq) (add 1042 (c142 s h eq) (add 916 (c104 s h eq) (add 1045 (c143 s h eq) (add 790 (c82 s h eq) (add 919 (c106 s h eq) (add 1048 (c144 s h eq) (add 922 (c107 s h eq) (add 928 (c108 s h eq) (add 1060 (c145 s h eq) (add 937 (c110 s h eq) (add 811 (c85 s h eq) (add 940 (c113 s h eq) (add 2350 (c226 s h eq) (add 814 (c86 s h eq) (add 943 (c115 s h eq) (add 946 (c116 s h eq) (add 949 (c117 s h eq) (add 952 (c118 s h eq) (add 1081 (c146 s h eq) (add 1468 (c152 s h eq) (add 1084 (c147 s h eq) (add 835 (c89 s h eq) (add 2374 (c227 s h eq) (add 838 (c90 s h eq) (add 970 (c119 s h eq) (add 847 (c92 s h eq) (add 976 (c120 s h eq) (add 1105 (c148 s h eq) (add 1492 (c153 s h eq) (add 1108 (c149 s h eq) (add 853 (c95 s h eq) (add 988 (c122 s h eq) (add 991 (c124 s h eq) (add 994 (c125 s h eq) (add 997 (c126 s h eq) (add 1000 (c127 s h eq) (add 1021 (c133 s h eq) (add 1012 (c129 s h eq) (add 1015 (c131 s h eq) (add 1018 (c132 s h eq) (add 892 (c98 s h eq) (add 1599 (c411 s h eq) (add 802 (c363 s h eq) (add 808 (c364 s h eq) (add 826 (c365 s h eq) (add 844 (c366 s h eq) (add 850 (c367 s h eq) (add 880 (c368 s h eq) (add 895 (c369 s h eq) (add 1571 (c370 s h eq) (add 1577 (c371 s h eq) (add 1583 (c372 s h eq) (add 855 (c373 s h eq) (add 1757 (c374 s h eq) (add 1760 (c375 s h eq) (add 831 (c416 s h eq) (add 845 (c396 s h eq) (add 1781 (c420 s h eq) (add 833 (c421 s h eq) (add 803 (c419 s h eq) (add 849 (c293 s h eq) (add 874 (c301 s h eq) (add 925 (c306 s h eq) (add 843 (c3 s h) (add 856 (c268 s h eq) (add 832 (c303 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c423 : Cut (present s) (2^803 ||| 2^1600) (2^1790) := propagate (add 1664 (c182 s h eq) (add 1793 (c214 s h eq) (add 1667 (c183 s h eq) (add 1796 (c215 s h eq) (add 1670 (c184 s h eq) (add 1799 (c216 s h eq) (add 1673 (c185 s h eq) (add 1676 (c186 s h eq) (add 1679 (c187 s h eq) (add 1685 (c188 s h eq) (add 1688 (c189 s h eq) (add 1691 (c190 s h eq) (add 1694 (c191 s h eq) (add 1697 (c192 s h eq) (add 1700 (c193 s h eq) (add 1829 (c217 s h eq) (add 1703 (c194 s h eq) (add 1832 (c218 s h eq) (add 2219 (c224 s h eq) (add 1835 (c219 s h eq) (add 1580 (c158 s h eq) (add 1838 (c220 s h eq) (add 2225 (c225 s h eq) (add 1841 (c221 s h eq) (add 1604 (c163 s h eq) (add 1739 (c197 s h eq) (add 1613 (c164 s h eq) (add 1616 (c165 s h eq) (add 1745 (c200 s h eq) (add 2387 (c228 s h eq) (add 1619 (c166 s h eq) (add 1748 (c203 s h eq) (add 1622 (c167 s h eq) (add 1751 (c206 s h eq) (add 2393 (c229 s h eq) (add 1625 (c168 s h eq) (add 1763 (c207 s h eq) (add 1766 (c208 s h eq) (add 1769 (c209 s h eq) (add 1643 (c171 s h eq) (add 1772 (c210 s h eq) (add 1775 (c211 s h eq) (add 1649 (c174 s h eq) (add 1652 (c177 s h eq) (add 1787 (c213 s h eq) (add 1655 (c180 s h eq) (add 1784 (c212 s h eq) (add 1661 (c181 s h eq) (add 1024 (c134 s h eq) (add 898 (c100 s h eq) (add 901 (c101 s h eq) (add 904 (c102 s h eq) (add 1033 (c136 s h eq) (add 1036 (c139 s h eq) (add 1039 (c141 s h eq) (add 1042 (c142 s h eq) (add 916 (c104 s h eq) (add 1045 (c143 s h eq) (add 790 (c82 s h eq) (add 919 (c106 s h eq) (add 1048 (c144 s h eq) (add 922 (c107 s h eq) (add 928 (c108 s h eq) (add 1060 (c145 s h eq) (add 937 (c110 s h eq) (add 811 (c85 s h eq) (add 940 (c113 s h eq) (add 2350 (c226 s h eq) (add 814 (c86 s h eq) (add 943 (c115 s h eq) (add 946 (c116 s h eq) (add 949 (c117 s h eq) (add 952 (c118 s h eq) (add 1081 (c146 s h eq) (add 1084 (c147 s h eq) (add 835 (c89 s h eq) (add 2374 (c227 s h eq) (add 838 (c90 s h eq) (add 970 (c119 s h eq) (add 847 (c92 s h eq) (add 976 (c120 s h eq) (add 1105 (c148 s h eq) (add 1108 (c149 s h eq) (add 853 (c95 s h eq) (add 988 (c122 s h eq) (add 991 (c124 s h eq) (add 994 (c125 s h eq) (add 997 (c126 s h eq) (add 1000 (c127 s h eq) (add 1021 (c133 s h eq) (add 1012 (c129 s h eq) (add 1015 (c131 s h eq) (add 1018 (c132 s h eq) (add 892 (c98 s h eq) (add 532 (c22 s h eq) (add 676 (c48 s h eq) (add 679 (c51 s h eq) (add 682 (c54 s h eq) (add 685 (c57 s h eq) (add 688 (c60 s h eq) (add 697 (c63 s h eq) (add 1468 (c152 s h eq) (add 700 (c66 s h eq) (add 586 (c31 s h eq) (add 592 (c34 s h eq) (add 721 (c73 s h eq) (add 1492 (c153 s h eq) (add 724 (c76 s h eq) (add 508 (c15 s h eq) (add 1607 (c394 s h eq) (add 1781 (c392 s h eq) (add 1760 (c391 s h eq) (add 1601 (c390 s h eq) (add 1595 (c389 s h eq) (add 874 (c386 s h eq) (add 856 (c385 s h eq) (add 844 (c384 s h eq) (add 832 (c383 s h eq) (add 826 (c382 s h eq) (add 808 (c381 s h eq) (add 604 (c347 s h eq) (add 802 (c294 s h eq) (add 1559 (c295 s h eq) (add 1571 (c296 s h eq) (add 1577 (c297 s h eq) (add 1583 (c298 s h eq) (add 850 (c300 s h eq) (add 895 (c305 s h eq) (add 925 (c306 s h eq) (add 1757 (c8 s h) (add 880 (c4 s h) (add 628 (c380 s h eq) (add 490 (c304 s h eq) (add 496 (c341 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c424 : Cut (present s) (2^845) (2^874 ||| 2^856 ||| 2^844 ||| 2^832 ||| 2^826 ||| 2^808 ||| 2^801) := propagate (add 1024 (c134 s h eq) (add 898 (c100 s h eq) (add 901 (c101 s h eq) (add 904 (c102 s h eq) (add 1033 (c136 s h eq) (add 1036 (c139 s h eq) (add 1039 (c141 s h eq) (add 1042 (c142 s h eq) (add 916 (c104 s h eq) (add 1045 (c143 s h eq) (add 790 (c82 s h eq) (add 919 (c106 s h eq) (add 1048 (c144 s h eq) (add 922 (c107 s h eq) (add 928 (c108 s h eq) (add 1060 (c145 s h eq) (add 937 (c110 s h eq) (add 811 (c85 s h eq) (add 940 (c113 s h eq) (add 2350 (c226 s h eq) (add 814 (c86 s h eq) (add 943 (c115 s h eq) (add 946 (c116 s h eq) (add 949 (c117 s h eq) (add 952 (c118 s h eq) (add 1081 (c146 s h eq) (add 1468 (c152 s h eq) (add 1084 (c147 s h eq) (add 835 (c89 s h eq) (add 2374 (c227 s h eq) (add 838 (c90 s h eq) (add 970 (c119 s h eq) (add 847 (c92 s h eq) (add 976 (c120 s h eq) (add 1105 (c148 s h eq) (add 1492 (c153 s h eq) (add 1108 (c149 s h eq) (add 853 (c95 s h eq) (add 988 (c122 s h eq) (add 991 (c124 s h eq) (add 994 (c125 s h eq) (add 997 (c126 s h eq) (add 1000 (c127 s h eq) (add 1021 (c133 s h eq) (add 1012 (c129 s h eq) (add 1015 (c131 s h eq) (add 1018 (c132 s h eq) (add 892 (c98 s h eq) (add 850 (c285 s h eq) (add 831 (c396 s h eq) (add 802 (c282 s h eq) (add 880 (c287 s h eq) (add 895 (c288 s h eq) (add 925 (c289 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c425 : Cut (present s) 0 (2^1606 ||| 2^801) := propagate (add 1576 (c155 s h eq) (add 1579 (c157 s h eq) (add 1582 (c407 s h eq) (add 1594 (c160 s h eq) (add 1603 (c162 s h eq) (add 1750 (c205 s h eq) (add 1747 (c202 s h eq) (add 1738 (c196 s h eq) (add 1744 (c199 s h eq) (add 1654 (c179 s h eq) (add 1651 (c176 s h eq) (add 1642 (c170 s h eq) (add 1648 (c173 s h eq) (add 1032 (c135 s h eq) (add 1419 (c151 s h eq) (add 1035 (c138 s h eq) (add 915 (c103 s h eq) (add 807 (c83 s h eq) (add 936 (c109 s h eq) (add 1323 (c150 s h eq) (add 939 (c112 s h eq) (add 825 (c87 s h eq) (add 846 (c91 s h eq) (add 1011 (c128 s h eq) (add 852 (c94 s h eq) (add 987 (c121 s h eq) (add 891 (c97 s h eq) (add 1024 (c134 s h eq) (add 898 (c100 s h eq) (add 901 (c101 s h eq) (add 904 (c102 s h eq) (add 1033 (c136 s h eq) (add 1036 (c139 s h eq) (add 1039 (c141 s h eq) (add 1042 (c142 s h eq) (add 916 (c104 s h eq) (add 1045 (c143 s h eq) (add 790 (c82 s h eq) (add 919 (c106 s h eq) (add 1048 (c144 s h eq) (add 922 (c107 s h eq) (add 928 (c108 s h eq) (add 1060 (c145 s h eq) (add 937 (c110 s h eq) (add 811 (c85 s h eq) (add 940 (c113 s h eq) (add 2350 (c226 s h eq) (add 814 (c86 s h eq) (add 943 (c115 s h eq) (add 946 (c116 s h eq) (add 949 (c117 s h eq) (add 952 (c118 s h eq) (add 1081 (c146 s h eq) (add 1468 (c152 s h eq) (add 1084 (c147 s h eq) (add 835 (c89 s h eq) (add 2374 (c227 s h eq) (add 838 (c90 s h eq) (add 970 (c119 s h eq) (add 847 (c92 s h eq) (add 976 (c120 s h eq) (add 1105 (c148 s h eq) (add 1492 (c153 s h eq) (add 1108 (c149 s h eq) (add 853 (c95 s h eq) (add 988 (c122 s h eq) (add 991 (c124 s h eq) (add 994 (c125 s h eq) (add 997 (c126 s h eq) (add 1000 (c127 s h eq) (add 1021 (c133 s h eq) (add 1012 (c129 s h eq) (add 1015 (c131 s h eq) (add 1018 (c132 s h eq) (add 892 (c98 s h eq) (add 1790 (c408 s h eq) (add 1558 (c415 s h eq) (add 1570 (c422 s h eq) (add 1600 (c7 s h) (add 808 (c381 s h eq) (add 826 (c382 s h eq) (add 832 (c383 s h eq) (add 844 (c384 s h eq) (add 856 (c385 s h eq) (add 874 (c386 s h eq) (add 849 (c388 s h eq) (add 803 (c423 s h eq) (add 845 (c424 s h eq) (add 833 (c419 s h eq) (add 831 (c241 s h eq) (add 855 (c242 s h eq) (add 880 (c259 s h eq) (add 895 (c269 s h eq) (add 925 (c270 s h eq) (add 843 (c3 s h) (add 850 (c267 s h eq) (add 802 (c265 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c426 : Cut (present s) (2^801 ||| 2^833) 0 := propagate (add 1650 (c175 s h eq) (add 1647 (c172 s h eq) (add 1641 (c169 s h eq) (add 1653 (c178 s h eq) (add 1749 (c204 s h eq) (add 1746 (c201 s h eq) (add 1743 (c198 s h eq) (add 1737 (c195 s h eq) (add 2037 (c222 s h eq) (add 1602 (c161 s h eq) (add 2133 (c223 s h eq) (add 1593 (c159 s h eq) (add 1578 (c156 s h eq) (add 1575 (c154 s h eq) (add 1024 (c134 s h eq) (add 898 (c100 s h eq) (add 901 (c101 s h eq) (add 904 (c102 s h eq) (add 1033 (c136 s h eq) (add 1036 (c139 s h eq) (add 1039 (c141 s h eq) (add 1042 (c142 s h eq) (add 916 (c104 s h eq) (add 1045 (c143 s h eq) (add 790 (c82 s h eq) (add 919 (c106 s h eq) (add 1048 (c144 s h eq) (add 922 (c107 s h eq) (add 928 (c108 s h eq) (add 1060 (c145 s h eq) (add 937 (c110 s h eq) (add 811 (c85 s h eq) (add 940 (c113 s h eq) (add 2350 (c226 s h eq) (add 814 (c86 s h eq) (add 943 (c115 s h eq) (add 946 (c116 s h eq) (add 949 (c117 s h eq) (add 952 (c118 s h eq) (add 1081 (c146 s h eq) (add 1468 (c152 s h eq) (add 1084 (c147 s h eq) (add 835 (c89 s h eq) (add 2374 (c227 s h eq) (add 838 (c90 s h eq) (add 970 (c119 s h eq) (add 847 (c92 s h eq) (add 976 (c120 s h eq) (add 1105 (c148 s h eq) (add 1492 (c153 s h eq) (add 1108 (c149 s h eq) (add 853 (c95 s h eq) (add 988 (c122 s h eq) (add 991 (c124 s h eq) (add 994 (c125 s h eq) (add 997 (c126 s h eq) (add 1000 (c127 s h eq) (add 1021 (c133 s h eq) (add 1012 (c129 s h eq) (add 1015 (c131 s h eq) (add 1018 (c132 s h eq) (add 892 (c98 s h eq) (add 1581 (c251 s h eq) (add 1605 (c252 s h eq) (add 1557 (c249 s h eq) (add 1569 (c250 s h eq) (add 1599 (c6 s h) (add 808 (c339 s h eq) (add 925 (c261 s h eq) (add 895 (c260 s h eq) (add 874 (c258 s h eq) (add 850 (c256 s h eq) (add 826 (c254 s h eq) (add 802 (c253 s h eq) (add 832 (c244 s h eq) (add 856 (c257 s h eq) (add 880 (c259 s h eq) (add 844 (c255 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c427 : Cut (present s) (2^880) 0 := propagate (add 533 (c23 s h eq) (add 677 (c49 s h eq) (add 680 (c52 s h eq) (add 2219 (c224 s h eq) (add 683 (c55 s h eq) (add 686 (c58 s h eq) (add 2225 (c225 s h eq) (add 689 (c61 s h eq) (add 698 (c64 s h eq) (add 701 (c67 s h eq) (add 587 (c32 s h eq) (add 593 (c35 s h eq) (add 722 (c74 s h eq) (add 725 (c77 s h eq) (add 509 (c16 s h eq) (add 532 (c22 s h eq) (add 676 (c48 s h eq) (add 679 (c51 s h eq) (add 682 (c54 s h eq) (add 685 (c57 s h eq) (add 688 (c60 s h eq) (add 697 (c63 s h eq) (add 1468 (c152 s h eq) (add 700 (c66 s h eq) (add 586 (c31 s h eq) (add 592 (c34 s h eq) (add 721 (c73 s h eq) (add 1492 (c153 s h eq) (add 724 (c76 s h eq) (add 508 (c15 s h eq) (add 497 (c277 s h eq) (add 490 (c304 s h eq) (add 629 (c326 s h eq) (add 491 (c338 s h eq) (add 496 (c341 s h eq) (add 628 (c387 s h eq) (add 605 (c2 s h) (add 604 (c1 s h) (add 0 (c345 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c428 : Cut (present s) (2^801 ||| 2^845) 0 := propagate (add 1575 (c154 s h eq) (add 1578 (c156 s h eq) (add 1593 (c159 s h eq) (add 2133 (c223 s h eq) (add 1602 (c161 s h eq) (add 2037 (c222 s h eq) (add 1737 (c195 s h eq) (add 1743 (c198 s h eq) (add 1746 (c201 s h eq) (add 1749 (c204 s h eq) (add 1653 (c178 s h eq) (add 1641 (c169 s h eq) (add 1647 (c172 s h eq) (add 1650 (c175 s h eq) (add 1024 (c134 s h eq) (add 898 (c100 s h eq) (add 901 (c101 s h eq) (add 904 (c102 s h eq) (add 1033 (c136 s h eq) (add 1036 (c139 s h eq) (add 1039 (c141 s h eq) (add 1042 (c142 s h eq) (add 916 (c104 s h eq) (add 1045 (c143 s h eq) (add 790 (c82 s h eq) (add 919 (c106 s h eq) (add 1048 (c144 s h eq) (add 922 (c107 s h eq) (add 928 (c108 s h eq) (add 1060 (c145 s h eq) (add 937 (c110 s h eq) (add 811 (c85 s h eq) (add 940 (c113 s h eq) (add 2350 (c226 s h eq) (add 814 (c86 s h eq) (add 943 (c115 s h eq) (add 946 (c116 s h eq) (add 949 (c117 s h eq) (add 952 (c118 s h eq) (add 1081 (c146 s h eq) (add 1468 (c152 s h eq) (add 1084 (c147 s h eq) (add 880 (c427 s h eq) (add 835 (c89 s h eq) (add 2374 (c227 s h eq) (add 838 (c90 s h eq) (add 970 (c119 s h eq) (add 847 (c92 s h eq) (add 976 (c120 s h eq) (add 1105 (c148 s h eq) (add 1492 (c153 s h eq) (add 1108 (c149 s h eq) (add 853 (c95 s h eq) (add 988 (c122 s h eq) (add 991 (c124 s h eq) (add 994 (c125 s h eq) (add 997 (c126 s h eq) (add 1000 (c127 s h eq) (add 1021 (c133 s h eq) (add 1012 (c129 s h eq) (add 1015 (c131 s h eq) (add 1018 (c132 s h eq) (add 892 (c98 s h eq) (add 850 (c285 s h eq) (add 856 (c276 s h eq) (add 844 (c275 s h eq) (add 1557 (c249 s h eq) (add 1569 (c250 s h eq) (add 1581 (c251 s h eq) (add 1605 (c252 s h eq) (add 802 (c253 s h eq) (add 826 (c254 s h eq) (add 874 (c258 s h eq) (add 895 (c260 s h eq) (add 925 (c261 s h eq) (add 832 (c274 s h eq) (add 1599 (c6 s h) (add 808 (c4 s h) (add 0 (c339 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c429 : Cut (present s) (2^845) 0 := propagate (add 1575 (c154 s h eq) (add 1578 (c156 s h eq) (add 1593 (c159 s h eq) (add 2133 (c223 s h eq) (add 1602 (c161 s h eq) (add 2037 (c222 s h eq) (add 1737 (c195 s h eq) (add 1743 (c198 s h eq) (add 1746 (c201 s h eq) (add 1749 (c204 s h eq) (add 1653 (c178 s h eq) (add 1641 (c169 s h eq) (add 1647 (c172 s h eq) (add 1650 (c175 s h eq) (add 1024 (c134 s h eq) (add 898 (c100 s h eq) (add 901 (c101 s h eq) (add 904 (c102 s h eq) (add 1033 (c136 s h eq) (add 1036 (c139 s h eq) (add 1039 (c141 s h eq) (add 1042 (c142 s h eq) (add 916 (c104 s h eq) (add 1045 (c143 s h eq) (add 790 (c82 s h eq) (add 919 (c106 s h eq) (add 1048 (c144 s h eq) (add 922 (c107 s h eq) (add 928 (c108 s h eq) (add 1060 (c145 s h eq) (add 937 (c110 s h eq) (add 811 (c85 s h eq) (add 940 (c113 s h eq) (add 2350 (c226 s h eq) (add 814 (c86 s h eq) (add 943 (c115 s h eq) (add 946 (c116 s h eq) (add 949 (c117 s h eq) (add 952 (c118 s h eq) (add 1081 (c146 s h eq) (add 1084 (c147 s h eq) (add 880 (c427 s h eq) (add 835 (c89 s h eq) (add 2374 (c227 s h eq) (add 838 (c90 s h eq) (add 970 (c119 s h eq) (add 847 (c92 s h eq) (add 976 (c120 s h eq) (add 1105 (c148 s h eq) (add 1108 (c149 s h eq) (add 853 (c95 s h eq) (add 988 (c122 s h eq) (add 991 (c124 s h eq) (add 994 (c125 s h eq) (add 997 (c126 s h eq) (add 1000 (c127 s h eq) (add 1021 (c133 s h eq) (add 1012 (c129 s h eq) (add 1015 (c131 s h eq) (add 1018 (c132 s h eq) (add 892 (c98 s h eq) (add 532 (c22 s h eq) (add 676 (c48 s h eq) (add 679 (c51 s h eq) (add 682 (c54 s h eq) (add 685 (c57 s h eq) (add 688 (c60 s h eq) (add 697 (c63 s h eq) (add 1468 (c152 s h eq) (add 700 (c66 s h eq) (add 586 (c31 s h eq) (add 592 (c34 s h eq) (add 721 (c73 s h eq) (add 1492 (c153 s h eq) (add 724 (c76 s h eq) (add 508 (c15 s h eq) (add 844 (c275 s h eq) (add 856 (c276 s h eq) (add 850 (c285 s h eq) (add 801 (c428 s h eq) (add 1599 (c411 s h eq) (add 1606 (c425 s h eq) (add 831 (c396 s h eq) (add 1557 (c325 s h eq) (add 604 (c348 s h eq) (add 628 (c378 s h eq) (add 1581 (c279 s h eq) (add 1605 (c281 s h eq) (add 808 (c283 s h eq) (add 832 (c284 s h eq) (add 895 (c288 s h eq) (add 925 (c289 s h eq) (add 802 (c282 s h eq) (add 1569 (c6 s h) (add 826 (c317 s h eq) (add 874 (c4 s h) (add 490 (c327 s h eq) (add 496 (c344 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c430 : Cut (present s) (2^874 ||| 2^1606) 0 := propagate (add 532 (c22 s h eq) (add 676 (c48 s h eq) (add 679 (c51 s h eq) (add 682 (c54 s h eq) (add 685 (c57 s h eq) (add 688 (c60 s h eq) (add 697 (c63 s h eq) (add 1468 (c152 s h eq) (add 700 (c66 s h eq) (add 586 (c31 s h eq) (add 592 (c34 s h eq) (add 721 (c73 s h eq) (add 1492 (c153 s h eq) (add 724 (c76 s h eq) (add 508 (c15 s h eq) (add 628 (c378 s h eq) (add 604 (c348 s h eq) (add 490 (c327 s h eq) (add 496 (c344 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c431 : Cut (present s) (2^490) (2^801) := propagate (add 845 (c429 s h eq) (add 1575 (c154 s h eq) (add 1578 (c156 s h eq) (add 1593 (c159 s h eq) (add 2133 (c223 s h eq) (add 1602 (c161 s h eq) (add 2037 (c222 s h eq) (add 1737 (c195 s h eq) (add 1743 (c198 s h eq) (add 1746 (c201 s h eq) (add 1749 (c204 s h eq) (add 1653 (c178 s h eq) (add 1641 (c169 s h eq) (add 1647 (c172 s h eq) (add 1650 (c175 s h eq) (add 1032 (c135 s h eq) (add 1419 (c151 s h eq) (add 1035 (c138 s h eq) (add 915 (c103 s h eq) (add 807 (c83 s h eq) (add 936 (c109 s h eq) (add 1323 (c150 s h eq) (add 939 (c112 s h eq) (add 825 (c87 s h eq) (add 846 (c91 s h eq) (add 1011 (c128 s h eq) (add 852 (c94 s h eq) (add 987 (c121 s h eq) (add 891 (c97 s h eq) (add 1606 (c425 s h eq) (add 803 (c320 s h eq) (add 833 (c419 s h eq) (add 1581 (c263 s h eq) (add 855 (c242 s h eq) (add 831 (c241 s h eq) (add 1557 (c325 s h eq) (add 1599 (c411 s h eq) (add 1605 (c406 s h eq) (add 843 (c399 s h eq) (add 1569 (c6 s h) (add 849 (c3 s h) (add 0 (c328 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c432 : Cut (present s) 0 (2^801) := propagate (add 845 (c429 s h eq) (add 532 (c22 s h eq) (add 676 (c48 s h eq) (add 679 (c51 s h eq) (add 682 (c54 s h eq) (add 685 (c57 s h eq) (add 688 (c60 s h eq) (add 697 (c63 s h eq) (add 700 (c66 s h eq) (add 586 (c31 s h eq) (add 592 (c34 s h eq) (add 721 (c73 s h eq) (add 724 (c76 s h eq) (add 508 (c15 s h eq) (add 1032 (c135 s h eq) (add 1419 (c151 s h eq) (add 1035 (c138 s h eq) (add 915 (c103 s h eq) (add 807 (c83 s h eq) (add 936 (c109 s h eq) (add 1323 (c150 s h eq) (add 939 (c112 s h eq) (add 825 (c87 s h eq) (add 846 (c91 s h eq) (add 1011 (c128 s h eq) (add 852 (c94 s h eq) (add 987 (c121 s h eq) (add 891 (c97 s h eq) (add 1024 (c134 s h eq) (add 898 (c100 s h eq) (add 901 (c101 s h eq) (add 904 (c102 s h eq) (add 1033 (c136 s h eq) (add 1036 (c139 s h eq) (add 1039 (c141 s h eq) (add 1042 (c142 s h eq) (add 916 (c104 s h eq) (add 1045 (c143 s h eq) (add 790 (c82 s h eq) (add 919 (c106 s h eq) (add 1048 (c144 s h eq) (add 922 (c107 s h eq) (add 928 (c108 s h eq) (add 1060 (c145 s h eq) (add 937 (c110 s h eq) (add 811 (c85 s h eq) (add 940 (c113 s h eq) (add 2350 (c226 s h eq) (add 814 (c86 s h eq) (add 943 (c115 s h eq) (add 946 (c116 s h eq) (add 949 (c117 s h eq) (add 952 (c118 s h eq) (add 1081 (c146 s h eq) (add 1468 (c152 s h eq) (add 1084 (c147 s h eq) (add 880 (c427 s h eq) (add 835 (c89 s h eq) (add 2374 (c227 s h eq) (add 838 (c90 s h eq) (add 970 (c119 s h eq) (add 847 (c92 s h eq) (add 976 (c120 s h eq) (add 1105 (c148 s h eq) (add 1492 (c153 s h eq) (add 1108 (c149 s h eq) (add 853 (c95 s h eq) (add 988 (c122 s h eq) (add 991 (c124 s h eq) (add 994 (c125 s h eq) (add 997 (c126 s h eq) (add 1000 (c127 s h eq) (add 1021 (c133 s h eq) (add 1012 (c129 s h eq) (add 1015 (c131 s h eq) (add 1018 (c132 s h eq) (add 892 (c98 s h eq) (add 1606 (c425 s h eq) (add 803 (c320 s h eq) (add 604 (c348 s h eq) (add 628 (c378 s h eq) (add 833 (c419 s h eq) (add 831 (c241 s h eq) (add 855 (c242 s h eq) (add 808 (c243 s h eq) (add 832 (c244 s h eq) (add 856 (c257 s h eq) (add 895 (c269 s h eq) (add 925 (c270 s h eq) (add 874 (c430 s h eq) (add 490 (c431 s h eq) (add 496 (c1 s h) (add 826 (c332 s h eq) (add 849 (c333 s h eq) (add 843 (c3 s h) (add 844 (c266 s h eq) (add 850 (c267 s h eq) (add 802 (c265 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c433 : Cut (present s) (2^803) 0 := propagate (add 801 (c432 s h eq) (add 0 (c292 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c434 : Cut (present s) (2^833) 0 := propagate (add 801 (c432 s h eq) (add 0 (c426 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c435 : Cut (present s) 0 0 := propagate (add 833 (c434 s h eq) (add 803 (c433 s h eq) (add 845 (c429 s h eq) (add 0 (c419 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
theorem close : False := c435 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch5x24
