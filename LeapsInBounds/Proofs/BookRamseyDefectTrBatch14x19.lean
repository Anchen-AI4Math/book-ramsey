module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch14x19
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 14) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 8724817984)
include s h in
private theorem c0 : Cut (present s) 0 15779788120757327783555527383249368349859067522225409698148839442362146047827099835653933559741244103090122922501116200292509141440865974743169359383302642506230648112143879225622746618759893749391579061245069390758063265100819582983153003448786334329437229469683597492029530725179356318192001024373871086365526703295080299112676918939283923954705638137146746941392233086722499658040237334215056873552294109693074198028651658686778584154418505021354958928311840863123277986901633411911259259281382913138681179031998393930057447124486889865692508981514600823901080524942649063568608834630723380514707798164919812096 := fullCut s h 0 0 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 2929572472099331784828309564096357112249548499497578530367827324938460828297195375842056867394429478972000622066517225624540660437597068049554069281953603913505438526138936145145799372598190148601978962650753022480875672278323084681728645410468619792856746462142570905305921747204260627574430212842831307899559856071198471306803830545492176035546101257789354258112924145785608804153155823104621019136 := fullCut s h 0 1 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 132628992916660373962133853930301482845662597356512346467862937634561184689913824225681314592890036854978498511623469472003866670753614740174241777393983753927069120715403287960542811567599132246291020547928213300207955265309311479288183539165106203611267074576756995896010611458884534078525395046004610302181936424231198877294491136524060993206889746448979225726351314425894531494875521129272661265114582887128749763077185042201368374161509132627778289861661320542665363588450704665326385405807375757529836631988713570751227974348627027135106440110337895116873834751269369635445948261267170267612411274526970785019461632 := fullCut s h 0 2 (by decide +kernel)
include s h in
private theorem c3 : Cut (present s) 0 183098279506203032585672015704386969199482413705851698374917369849420985780086005305877235245851728489316944339497484754780429915965542750682949059141366734294675440044706736507860114919540449689313190055457232081105078824179388482077994540568642580920213935573309362169655245848778659479923850608012367578914746492895813028865172059148701395397665831015802559948013265690504273965218544476265381888 := fullCut s h 1 0 (by decide +kernel)
include s h in
private theorem c4 : Cut (present s) 0 4417837447841865900066689543189578896986287084293146542598139064537288903714291130234725768672139304101941206953318266262391852701848091232306005724741015368345667770284902425217887446737044835351136985018733322472908570368728067551722810828752336802977773745210430552627279555242953734109523152039608822850241743330264949674998758473670738926675526173810968690318777917290925179997943290438230386887059926976132939612752484075393518240289847702722044671770288458389056335751048981679936837858801423359947964762985709938768908836004150215683834666926469487902967783071792555476424911855317572700742740475459412411088985419772675852954994338942372970671137087529096905749888700309806730365877383260114843800946343936 := fullCut s h 1 1 (by decide +kernel)
include s h in
private theorem c5 : Cut (present s) 0 2352409944012277675519151625596044651051550471929463636846356255480703001280228570145843013078308713986711571929771253762462378423660880374485205571607912878512945045000144228880914963222128134684029126899218342358118956434916920929377666320385959217725013987312542395568693838782275759720952632963089624984386817553391475430840296548105316191338094229033547438944942534908281101525989772929668325248811985544917458501146216357879024830442557507667977696772892445780492978916068149062873322512405451667303615867204906085609967295022836082226084522854957996125872116598882310872840731212274520086838136547368731010406441477548421698789211418848213923109827901209938798752537621156732303596369073730983187878708945535107072 := fullCut s h 1 2 (by decide +kernel)
include s h in
private theorem c6 : Cut (present s) 0 15779788120757327783555527383249368349859067522225409698148839442362146047827099835653969758880947559600979776161646540901705543083448954044873844296857381449873611586744613847093036609897659645221407252256238704304731508306176201291056691378396318558196494985221505825018113145730501090219098142361452919688135995031315661593747523241242385605573660958974575782027139745317195099178572068690106052297032012617744149286003969865911907355071950106997698064683120179775431511861623226045140490177397106441372138710520495027537533436829457158890507085436271779797422971153817161441040463535214235469474361218349137920 := fullCut s h 2 0 (by decide +kernel)
include s h in
private theorem c7 : Cut (present s) 0 4417837447841865900066689543189578896986287084293146542598139064537288903714291130234725768672139304101941206953318266262391852701848091232306005724741015368345667770284902425217887446737117233630543898040447029793969251587120870836888769432161306630087251632496357501828748798183533716385054943699265204872580370421038060172625069369821149253207911457478916049308719449650097435856702077758571618221895759816286134843762998647120279196346757307556909988244846200427836307480981079078556675248936451864344322378025330851056463104671115117038976082386615840350979058966941471550187485672804274856594171559717377385951195109522835032427021334745245985691039456911321522512335445807034963731504656657600663969951907840 := fullCut s h 2 1 (by decide +kernel)
include s h in
private theorem c8 : Cut (present s) 0 2352409944012277675519151625596044651051550471929463636846356255480703001280228570145843013078308714119340564846431627724596232353962363220147802928120259346375882679740885244821609686239664079095806720529526800037578055133411220369933719201075662676055464666808777693419254146288757841831279830044550726582053913039525390817648200689834494262506474123734657980505388251611504817348047914213711708408020186165454030537631067032661884001805821066629814187129016935325430404380284240549294235564612713372952310197733655455794922023930338887512947149329696595380188763866976572820685531722585814377962896181981540182809325436975395462796910587302526770345748185698055583614693370626483183782651343867203285643496358150144000 := fullCut s h 2 2 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^418) 0 := oneCut s h eq 418 5313 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^419) 0 := oneCut s h eq 419 5313 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^423) 0 := oneCut s h eq 423 5133 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^441) 0 := oneCut s h eq 441 5139 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^495) 0 := oneCut s h eq 495 5253 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^498) 0 := oneCut s h eq 498 5172 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^499) 0 := oneCut s h eq 499 5172 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^500) 0 := oneCut s h eq 500 5172 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^516) 0 := oneCut s h eq 516 1028 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^517) 0 := oneCut s h eq 517 1028 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^518) 0 := oneCut s h eq 518 1028 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^519) 0 := oneCut s h eq 519 1028 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^522) 0 := oneCut s h eq 522 1028 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^523) 0 := oneCut s h eq 523 1028 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^524) 0 := oneCut s h eq 524 1028 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^525) 0 := oneCut s h eq 525 1028 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^531) 0 := oneCut s h eq 531 5265 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^534) 0 := oneCut s h eq 534 1040 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^535) 0 := oneCut s h eq 535 1040 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^536) 0 := oneCut s h eq 536 1040 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^537) 0 := oneCut s h eq 537 1040 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^540) 0 := oneCut s h eq 540 5156 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^546) 0 := oneCut s h eq 546 4150 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^552) 0 := oneCut s h eq 552 5172 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^553) 0 := oneCut s h eq 553 5172 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^554) 0 := oneCut s h eq 554 5172 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^558) 0 := oneCut s h eq 558 1040 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^559) 0 := oneCut s h eq 559 1040 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^560) 0 := oneCut s h eq 560 1040 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^561) 0 := oneCut s h eq 561 1040 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^564) 0 := oneCut s h eq 564 4156 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^570) 0 := oneCut s h eq 570 4150 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^585) 0 := oneCut s h eq 585 4291 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^603) 0 := oneCut s h eq 603 4297 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^606) 0 := oneCut s h eq 606 1088 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^607) 0 := oneCut s h eq 607 1088 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^608) 0 := oneCut s h eq 608 1088 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^609) 0 := oneCut s h eq 609 4171 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^612) 0 := oneCut s h eq 612 5132 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^618) 0 := oneCut s h eq 618 1088 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^630) 0 := oneCut s h eq 630 5138 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^654) 0 := oneCut s h eq 654 1088 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^675) 0 := oneCut s h eq 675 5185 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^681) 0 := oneCut s h eq 681 4291 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^684) 0 := oneCut s h eq 684 5412 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^699) 0 := oneCut s h eq 699 4297 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^702) 0 := oneCut s h eq 702 1088 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^703) 0 := oneCut s h eq 703 1088 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^704) 0 := oneCut s h eq 704 1088 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^705) 0 := oneCut s h eq 705 4171 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^708) 0 := oneCut s h eq 708 4204 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^720) 0 := oneCut s h eq 720 5680 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^726) 0 := oneCut s h eq 726 4210 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^807) 0 := oneCut s h eq 807 5388 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^809) 0 := oneCut s h eq 809 5388 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^811) 0 := oneCut s h eq 811 5382 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^825) 0 := oneCut s h eq 825 5394 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^827) 0 := oneCut s h eq 827 5394 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^835) 0 := oneCut s h eq 835 5170 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^846) 0 := oneCut s h eq 846 5394 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^848) 0 := oneCut s h eq 848 5394 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^852) 0 := oneCut s h eq 852 5164 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^853) 0 := oneCut s h eq 853 5164 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^854) 0 := oneCut s h eq 854 5164 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^859) 0 := oneCut s h eq 859 9278 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^874) 0 := oneCut s h eq 874 5410 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^880) 0 := oneCut s h eq 880 5156 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^895) 0 := oneCut s h eq 895 5410 (by decide +kernel)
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
private theorem c88 : Cut (present s) (2^943) 0 := oneCut s h eq 943 4402 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^946) 0 := oneCut s h eq 946 4402 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^949) 0 := oneCut s h eq 949 4156 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^952) 0 := oneCut s h eq 952 4156 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^970) 0 := oneCut s h eq 970 5123 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^976) 0 := oneCut s h eq 976 5189 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^987) 0 := oneCut s h eq 987 1088 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^988) 0 := oneCut s h eq 988 1088 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^989) 0 := oneCut s h eq 989 1088 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^991) 0 := oneCut s h eq 991 1088 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^994) 0 := oneCut s h eq 994 4171 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^997) 0 := oneCut s h eq 997 5132 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^1000) 0 := oneCut s h eq 1000 4173 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^1011) 0 := oneCut s h eq 1011 5187 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^1012) 0 := oneCut s h eq 1012 5187 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^1013) 0 := oneCut s h eq 1013 5187 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^1015) 0 := oneCut s h eq 1015 1026 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^1018) 0 := oneCut s h eq 1018 4179 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^1035) 0 := oneCut s h eq 1035 1088 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^1036) 0 := oneCut s h eq 1036 1088 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^1037) 0 := oneCut s h eq 1037 1088 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^1039) 0 := oneCut s h eq 1039 1026 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^1042) 0 := oneCut s h eq 1042 4171 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^1045) 0 := oneCut s h eq 1045 5164 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^1081) 0 := oneCut s h eq 1081 5480 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^1084) 0 := oneCut s h eq 1084 1088 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^1105) 0 := oneCut s h eq 1105 5170 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^1108) 0 := oneCut s h eq 1108 5488 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^1233) 0 := oneCut s h eq 1233 1088 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^1282) 0 := oneCut s h eq 1282 1088 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^1323) 0 := oneCut s h eq 1323 5172 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^1327) 0 := oneCut s h eq 1327 4402 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 5644 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 5644 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5644 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5644 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 5650 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 5650 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 5170 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 5170 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^1604) 0 := oneCut s h eq 1604 5170 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^1616) 0 := oneCut s h eq 1616 5650 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^1622) 0 := oneCut s h eq 1622 5164 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^1628) 0 := oneCut s h eq 1628 9278 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 5668 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 5668 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 5172 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^1651) 0 := oneCut s h eq 1651 5172 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^1652) 0 := oneCut s h eq 1652 5172 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^1661) 0 := oneCut s h eq 1661 5672 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^1664) 0 := oneCut s h eq 1664 5672 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^1670) 0 := oneCut s h eq 1670 4652 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^1673) 0 := oneCut s h eq 1673 4652 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^1676) 0 := oneCut s h eq 1676 4652 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^1679) 0 := oneCut s h eq 1679 4652 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^1685) 0 := oneCut s h eq 1685 5168 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^1688) 0 := oneCut s h eq 1688 4658 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^1691) 0 := oneCut s h eq 1691 4658 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^1694) 0 := oneCut s h eq 1694 4660 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^1697) 0 := oneCut s h eq 1697 4660 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^1700) 0 := oneCut s h eq 1700 4150 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^1703) 0 := oneCut s h eq 1703 4150 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 1088 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 1088 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^1739) 0 := oneCut s h eq 1739 1088 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^1743) 0 := oneCut s h eq 1743 5193 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^1744) 0 := oneCut s h eq 1744 5193 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^1745) 0 := oneCut s h eq 1745 5193 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 1088 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 1088 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^1751) 0 := oneCut s h eq 1751 1088 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^1757) 0 := oneCut s h eq 1757 5129 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^1760) 0 := oneCut s h eq 1760 1088 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^1763) 0 := oneCut s h eq 1763 4171 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^1766) 0 := oneCut s h eq 1766 1032 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^1769) 0 := oneCut s h eq 1769 4173 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^1772) 0 := oneCut s h eq 1772 1032 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^1775) 0 := oneCut s h eq 1775 4171 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^1781) 0 := oneCut s h eq 1781 5201 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^1784) 0 := oneCut s h eq 1784 5138 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^1787) 0 := oneCut s h eq 1787 4179 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^1796) 0 := oneCut s h eq 1796 5170 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^1832) 0 := oneCut s h eq 1832 5730 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^1835) 0 := oneCut s h eq 1835 1088 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^1838) 0 := oneCut s h eq 1838 5164 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^1841) 0 := oneCut s h eq 1841 5732 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^1965) 0 := oneCut s h eq 1965 1088 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 5172 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^2051) 0 := oneCut s h eq 2051 1088 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^2060) 0 := oneCut s h eq 2060 4652 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 1088 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 5170 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 1088 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^2393) 0 := oneCut s h eq 2393 5164 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^427 ||| 2^428) 0 := pairCut s h eq 428 427 67376268 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^427 ||| 2^491) 0 := pairCut s h eq 491 427 75503628 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^427 ||| 2^680) 0 := pairCut s h eq 680 427 75503628 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^427 ||| 2^1581) 0 := pairCut s h eq 1581 427 67640332 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^427 ||| 2^1599) 0 := pairCut s h eq 1599 427 134485552 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^427 ||| 2^1605) 0 := pairCut s h eq 1605 427 134485552 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^427 ||| 2^1653) 0 := pairCut s h eq 1653 427 134485552 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^427 ||| 2^1582) 0 := pairCut s h eq 1582 427 67640332 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^427 ||| 2^1600) 0 := pairCut s h eq 1600 427 75503152 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^427 ||| 2^1606) 0 := pairCut s h eq 1606 427 75503152 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^427 ||| 2^1654) 0 := pairCut s h eq 1654 427 134485552 (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^427 ||| 2^808) 0 := pairCut s h eq 808 427 67378188 (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^427 ||| 2^814) 0 := pairCut s h eq 814 427 67376398 (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^427 ||| 2^826) 0 := pairCut s h eq 826 427 67246092 (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^427 ||| 2^1577) 0 := pairCut s h eq 1577 427 67640332 (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) (2^427 ||| 2^1580) 0 := pairCut s h eq 1580 427 67640332 (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^427 ||| 2^1583) 0 := pairCut s h eq 1583 427 67640332 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^417 ||| 2^427) 0 := pairCut s h eq 417 427 142611521 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^426 ||| 2^427) 0 := pairCut s h eq 426 427 67377292 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^427 ||| 2^429) 0 := pairCut s h eq 429 427 67376269 (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^427 ||| 2^802 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {427,802,1557,1558} {4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^427 ||| 2^838 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {427,838,1557,1558} {1,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^427 ||| 2^856) 0 := pairCut s h eq 856 427 67378188 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^427 ||| 2^862) 0 := pairCut s h eq 862 427 67245326 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1559) 0 := manyCut s h eq {1557,1558,1559} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1571) 0 := manyCut s h eq {1557,1558,1571} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^1558 ||| 2^1583) 0 := pairCut s h eq 1583 1558 201333832 (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1595) 0 := manyCut s h eq {1557,1558,1595} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1601) 0 := manyCut s h eq {1557,1558,1601} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1607) 0 := manyCut s h eq {1557,1558,1607} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1619) 0 := manyCut s h eq {1557,1558,1619} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1625) 0 := manyCut s h eq {1557,1558,1625} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1631) 0 := manyCut s h eq {1557,1558,1631} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c215 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1643) 0 := manyCut s h eq {1557,1558,1643} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1649) 0 := manyCut s h eq {1557,1558,1649} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1655) 0 := manyCut s h eq {1557,1558,1655} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c218 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1667) 0 := manyCut s h eq {1557,1558,1667} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1748) 0 := manyCut s h eq {1557,1558,1748} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^1558 ||| 2^1790) 0 := pairCut s h eq 1790 1558 100668456 (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^405 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {405,1557,1558} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^801 ||| 2^1613) 0 := pairCut s h eq 801 1613 470357314 (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) (2^849 ||| 2^1613) 0 := pairCut s h eq 849 1613 404297026 (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) (2^855 ||| 2^1613) 0 := pairCut s h eq 855 1613 404296996 (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) (2^891 ||| 2^1613) 0 := pairCut s h eq 891 1613 470357284 (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^939 ||| 2^1613) 0 := pairCut s h eq 939 1613 100668708 (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^803 ||| 2^1613) 0 := pairCut s h eq 803 1613 201332034 (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^833 ||| 2^1613) 0 := pairCut s h eq 833 1613 201332004 (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^851 ||| 2^1613) 0 := pairCut s h eq 851 1613 404297026 (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) (2^857 ||| 2^1613) 0 := pairCut s h eq 857 1613 404296996 (by decide +kernel)
include s h eq in
private theorem c231 : Cut (present s) (2^893 ||| 2^1613) 0 := pairCut s h eq 893 1613 201332004 (by decide +kernel)
include s h eq in
private theorem c232 : Cut (present s) (2^941 ||| 2^1613) 0 := pairCut s h eq 941 1613 372774180 (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^1034 ||| 2^1613) 0 := pairCut s h eq 1034 1613 374871362 (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) (2^405 ||| 2^1613) 0 := pairCut s h eq 405 1613 478222872 (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^680 ||| 2^845) 0 := pairCut s h eq 680 845 83891394 (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) (2^843 ||| 2^845 ||| 2^1613) 0 := manyCut s h eq {843,845,1613} {1,2,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^464 ||| 2^831) 0 := pairCut s h eq 464 831 68163876 (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^680 ||| 2^831) 0 := pairCut s h eq 680 831 83891394 (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) (2^790 ||| 2^831) 0 := pairCut s h eq 790 831 17039620 (by decide +kernel)
include s h eq in
private theorem c240 : Cut (present s) (2^831 ||| 2^832) 0 := pairCut s h eq 832 831 17039620 (by decide +kernel)
include s h eq in
private theorem c241 : Cut (present s) (2^831 ||| 2^844 ||| 2^845) 0 := manyCut s h eq {831,844,845} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c242 : Cut (present s) (2^831 ||| 2^845 ||| 2^847) 0 := manyCut s h eq {831,845,847} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c243 : Cut (present s) (2^845 ||| 2^850) 0 := pairCut s h eq 850 845 201333826 (by decide +kernel)
include s h eq in
private theorem c244 : Cut (present s) (2^427 ||| 2^940) 0 := pairCut s h eq 940 427 470554160 (by decide +kernel)
include s h eq in
private theorem c245 : Cut (present s) (2^831 ||| 2^1021) 0 := pairCut s h eq 1021 831 17039620 (by decide +kernel)
include s h eq in
private theorem c246 : Cut (present s) (2^831 ||| 2^1033) 0 := pairCut s h eq 1033 831 151000138 (by decide +kernel)
include s h eq in
private theorem c247 : Cut (present s) (2^1060 ||| 2^1613) 0 := pairCut s h eq 1060 1613 474028568 (by decide +kernel)
include s h eq in
private theorem c248 : Cut (present s) (2^427 ||| 2^468) 0 := pairCut s h eq 468 427 67376268 (by decide +kernel)
include s h eq in
private theorem c249 : Cut (present s) (2^427 ||| 2^474) 0 := pairCut s h eq 474 427 67376270 (by decide +kernel)
include s h eq in
private theorem c250 : Cut (present s) (2^427 ||| 2^489) 0 := pairCut s h eq 489 427 142612492 (by decide +kernel)
include s h eq in
private theorem c251 : Cut (present s) (2^501 ||| 2^831) 0 := pairCut s h eq 501 831 67378468 (by decide +kernel)
include s h eq in
private theorem c252 : Cut (present s) (2^515 ||| 2^845 ||| 2^892 ||| 2^1613) 0 := manyCut s h eq {515,845,892,1613} {0,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c253 : Cut (present s) (2^417 ||| 2^512) 0 := pairCut s h eq 417 512 201331777 (by decide +kernel)
include s h eq in
private theorem c254 : Cut (present s) (2^429 ||| 2^512) 0 := pairCut s h eq 429 512 75502661 (by decide +kernel)
include s h eq in
private theorem c255 : Cut (present s) (2^427 ||| 2^450 ||| 2^512) 0 := manyCut s h eq {427,450,512} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c256 : Cut (present s) (2^465 ||| 2^512) 0 := pairCut s h eq 465 512 75502673 (by decide +kernel)
include s h eq in
private theorem c257 : Cut (present s) (2^474 ||| 2^512) 0 := pairCut s h eq 474 512 608050196 (by decide +kernel)
include s h eq in
private theorem c258 : Cut (present s) (2^489 ||| 2^512) 0 := pairCut s h eq 489 512 201337941 (by decide +kernel)
include s h eq in
private theorem c259 : Cut (present s) (2^507 ||| 2^512) 0 := pairCut s h eq 507 512 201337941 (by decide +kernel)
include s h eq in
private theorem c260 : Cut (present s) (2^510 ||| 2^512) 0 := pairCut s h eq 510 512 279580842 (by decide +kernel)
include s h eq in
private theorem c261 : Cut (present s) (2^512 ||| 2^513) 0 := pairCut s h eq 513 512 279580842 (by decide +kernel)
include s h eq in
private theorem c262 : Cut (present s) (2^427 ||| 2^555) 0 := pairCut s h eq 555 427 75503152 (by decide +kernel)
include s h eq in
private theorem c263 : Cut (present s) (2^594 ||| 2^892) 0 := pairCut s h eq 594 892 83891270 (by decide +kernel)
include s h eq in
private theorem c264 : Cut (present s) (2^648 ||| 2^1613) 0 := pairCut s h eq 648 1613 340334168 (by decide +kernel)
include s h eq in
private theorem c265 : Cut (present s) (2^512 ||| 2^678) 0 := pairCut s h eq 678 512 350366741 (by decide +kernel)
include s h eq in
private theorem c266 : Cut (present s) (2^512 ||| 2^696) 0 := pairCut s h eq 696 512 350759957 (by decide +kernel)
include s h eq in
private theorem c267 : Cut (present s) (2^512 ||| 2^898) 0 := pairCut s h eq 512 898 287969578 (by decide +kernel)
include s h eq in
private theorem c268 : Cut (present s) (2^515 ||| 2^898) 0 := pairCut s h eq 515 898 271257643 (by decide +kernel)
include s h eq in
private theorem c269 : Cut (present s) (2^491 ||| 2^1829) 0 := pairCut s h eq 491 1829 348200001 (by decide +kernel)
include s h eq in
private theorem c270 : Cut (present s) (2^509 ||| 2^1829) 0 := pairCut s h eq 509 1829 348200001 (by decide +kernel)
include s h eq in
private theorem c271 : Cut (present s) (2^512 ||| 2^1829) 0 := pairCut s h eq 512 1829 474028097 (by decide +kernel)
include s h eq in
private theorem c272 : Cut (present s) (2^515 ||| 2^1829) 0 := pairCut s h eq 515 1829 71310401 (by decide +kernel)
include s h eq in
private theorem c273 : Cut (present s) (2^680 ||| 2^1829) 0 := pairCut s h eq 680 1829 71310401 (by decide +kernel)
include s h eq in
private theorem c274 : Cut (present s) (2^698 ||| 2^1829) 0 := pairCut s h eq 698 1829 71310401 (by decide +kernel)
include s h eq in
private theorem c275 : Cut (present s) (2^790 ||| 2^1829) 0 := pairCut s h eq 790 1829 474027270 (by decide +kernel)
include s h eq in
private theorem c276 : Cut (present s) (2^808 ||| 2^1829) 0 := pairCut s h eq 808 1829 407442444 (by decide +kernel)
include s h eq in
private theorem c277 : Cut (present s) (2^814 ||| 2^1829) 0 := pairCut s h eq 814 1829 71308550 (by decide +kernel)
include s h eq in
private theorem c278 : Cut (present s) (2^826 ||| 2^1829) 0 := pairCut s h eq 826 1829 339940370 (by decide +kernel)
include s h eq in
private theorem c279 : Cut (present s) (2^464 ||| 2^849) 0 := pairCut s h eq 849 464 67247122 (by decide +kernel)
include s h eq in
private theorem c280 : Cut (present s) (2^464 ||| 2^855) 0 := pairCut s h eq 855 464 135271716 (by decide +kernel)
include s h eq in
private theorem c281 : Cut (present s) (2^464 ||| 2^939) 0 := pairCut s h eq 939 464 135271716 (by decide +kernel)
include s h eq in
private theorem c282 : Cut (present s) (2^1032 ||| 2^1558) 0 := pairCut s h eq 1032 1558 100668744 (by decide +kernel)
include s h eq in
private theorem c283 : Cut (present s) (2^464 ||| 2^833) 0 := pairCut s h eq 833 464 75502884 (by decide +kernel)
include s h eq in
private theorem c284 : Cut (present s) (2^464 ||| 2^851) 0 := pairCut s h eq 851 464 67247122 (by decide +kernel)
include s h eq in
private theorem c285 : Cut (present s) (2^464 ||| 2^857) 0 := pairCut s h eq 857 464 75502884 (by decide +kernel)
include s h eq in
private theorem c286 : Cut (present s) (2^405 ||| 2^427 ||| 2^464) 0 := manyCut s h eq {405,427,464} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c287 : Cut (present s) (2^417 ||| 2^464) 0 := pairCut s h eq 417 464 142611521 (by decide +kernel)
include s h eq in
private theorem c288 : Cut (present s) (2^429 ||| 2^464) 0 := pairCut s h eq 429 464 75502661 (by decide +kernel)
include s h eq in
private theorem c289 : Cut (present s) (2^450 ||| 2^464) 0 := pairCut s h eq 450 464 68162706 (by decide +kernel)
include s h eq in
private theorem c290 : Cut (present s) (2^427 ||| 2^459 ||| 2^464) 0 := manyCut s h eq {427,459,464} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c291 : Cut (present s) (2^462 ||| 2^464) 0 := pairCut s h eq 462 464 68163730 (by decide +kernel)
include s h eq in
private theorem c292 : Cut (present s) (2^464 ||| 2^465) 0 := pairCut s h eq 465 464 68162707 (by decide +kernel)
include s h eq in
private theorem c293 : Cut (present s) (2^464 ||| 2^474) 0 := pairCut s h eq 474 464 68162714 (by decide +kernel)
include s h eq in
private theorem c294 : Cut (present s) (2^464 ||| 2^501) 0 := pairCut s h eq 501 464 75502884 (by decide +kernel)
include s h eq in
private theorem c295 : Cut (present s) (2^464 ||| 2^507) 0 := pairCut s h eq 507 464 142612498 (by decide +kernel)
include s h eq in
private theorem c296 : Cut (present s) (2^427 ||| 2^464 ||| 2^510) 0 := manyCut s h eq {427,464,510} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c297 : Cut (present s) (2^427 ||| 2^464 ||| 2^513) 0 := manyCut s h eq {427,464,513} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c298 : Cut (present s) (2^427 ||| 2^594) 0 := pairCut s h eq 594 427 340137158 (by decide +kernel)
include s h eq in
private theorem c299 : Cut (present s) (2^464 ||| 2^648) 0 := pairCut s h eq 648 464 341316824 (by decide +kernel)
include s h eq in
private theorem c300 : Cut (present s) (2^427 ||| 2^678) 0 := pairCut s h eq 678 427 142612492 (by decide +kernel)
include s h eq in
private theorem c301 : Cut (present s) (2^464 ||| 2^696) 0 := pairCut s h eq 696 464 142612498 (by decide +kernel)
include s h eq in
private theorem c302 : Cut (present s) (2^427 ||| 2^515 ||| 2^1570) 0 := manyCut s h eq {427,515,1570} {0,1,3} {0} 1 (by decide +kernel)
include s h eq in
private theorem c303 : Cut (present s) (2^801 ||| 2^1570) 0 := pairCut s h eq 801 1570 271847476 (by decide +kernel)
include s h eq in
private theorem c304 : Cut (present s) (2^891 ||| 2^1570) 0 := pairCut s h eq 891 1570 407442724 (by decide +kernel)
include s h eq in
private theorem c305 : Cut (present s) (2^1032 ||| 2^1557) 0 := pairCut s h eq 1032 1557 100668744 (by decide +kernel)
include s h eq in
private theorem c306 : Cut (present s) (2^1557 ||| 2^1559 ||| 2^1570) 0 := manyCut s h eq {1557,1559,1570} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c307 : Cut (present s) (2^1570 ||| 2^1571) 0 := pairCut s h eq 1571 1570 271847476 (by decide +kernel)
include s h eq in
private theorem c308 : Cut (present s) (2^1557 ||| 2^1570 ||| 2^1595) 0 := manyCut s h eq {1557,1570,1595} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c309 : Cut (present s) (2^1557 ||| 2^1570 ||| 2^1607) 0 := manyCut s h eq {1557,1570,1607} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c310 : Cut (present s) (2^1570 ||| 2^1619) 0 := pairCut s h eq 1619 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c311 : Cut (present s) (2^1570 ||| 2^1631) 0 := pairCut s h eq 1631 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c312 : Cut (present s) (2^1557 ||| 2^1570 ||| 2^1643) 0 := manyCut s h eq {1557,1570,1643} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c313 : Cut (present s) (2^1570 ||| 2^1649) 0 := pairCut s h eq 1649 1570 167777316 (by decide +kernel)
include s h eq in
private theorem c314 : Cut (present s) (2^1570 ||| 2^1655) 0 := pairCut s h eq 1655 1570 167777332 (by decide +kernel)
include s h eq in
private theorem c315 : Cut (present s) (2^1570 ||| 2^1667) 0 := pairCut s h eq 1667 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c316 : Cut (present s) (2^1557 ||| 2^1570 ||| 2^1748) 0 := manyCut s h eq {1557,1570,1748} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c317 : Cut (present s) (2^405 ||| 2^1570) 0 := pairCut s h eq 405 1570 344136264 (by decide +kernel)
include s h eq in
private theorem c318 : Cut (present s) (2^698 ||| 2^1601) 0 := pairCut s h eq 698 1601 142611656 (by decide +kernel)
include s h eq in
private theorem c319 : Cut (present s) (2^832 ||| 2^1601) 0 := pairCut s h eq 832 1601 201333920 (by decide +kernel)
include s h eq in
private theorem c320 : Cut (present s) (2^680 ||| 2^843) 0 := pairCut s h eq 680 843 83891394 (by decide +kernel)
include s h eq in
private theorem c321 : Cut (present s) (2^843 ||| 2^1021) 0 := pairCut s h eq 1021 843 83891234 (by decide +kernel)
include s h eq in
private theorem c322 : Cut (present s) (2^459 ||| 2^843 ||| 2^845) 0 := manyCut s h eq {459,843,845} {1,2,5,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c323 : Cut (present s) (2^427 ||| 2^465) 0 := pairCut s h eq 465 427 75502673 (by decide +kernel)
include s h eq in
private theorem c324 : Cut (present s) (2^427 ||| 2^459 ||| 2^512) 0 := manyCut s h eq {427,459,512} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c325 : Cut (present s) (2^427 ||| 2^462 ||| 2^512) 0 := manyCut s h eq {427,462,512} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c326 : Cut (present s) (2^427 ||| 2^501 ||| 2^512) 0 := manyCut s h eq {427,501,512} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c327 : Cut (present s) (2^555 ||| 2^1570) 0 := pairCut s h eq 555 1570 100668468 (by decide +kernel)
include s h eq in
private theorem c328 : Cut (present s) (2^594 ||| 2^843) 0 := pairCut s h eq 594 843 83891270 (by decide +kernel)
include s h eq in
private theorem c329 : Cut (present s) (2^648 ||| 2^1601) 0 := pairCut s h eq 648 1601 100668616 (by decide +kernel)
include s h eq in
private theorem c330 : Cut (present s) (2^680 ||| 2^1034) 0 := pairCut s h eq 680 1034 71310658 (by decide +kernel)
include s h eq in
private theorem c331 : Cut (present s) (2^698 ||| 2^1034) 0 := pairCut s h eq 698 1034 4718664 (by decide +kernel)
include s h eq in
private theorem c332 : Cut (present s) (2^801 ||| 2^1034) 0 := pairCut s h eq 801 1034 71309642 (by decide +kernel)
include s h eq in
private theorem c333 : Cut (present s) (2^1032 ||| 2^1034) 0 := pairCut s h eq 1032 1034 4718664 (by decide +kernel)
include s h eq in
private theorem c334 : Cut (present s) (2^802 ||| 2^1034) 0 := pairCut s h eq 802 1034 71309642 (by decide +kernel)
include s h eq in
private theorem c335 : Cut (present s) (2^814 ||| 2^1034) 0 := pairCut s h eq 814 1034 71308620 (by decide +kernel)
include s h eq in
private theorem c336 : Cut (present s) (2^832 ||| 2^1034) 0 := pairCut s h eq 832 1034 151001162 (by decide +kernel)
include s h eq in
private theorem c337 : Cut (present s) (2^459 ||| 2^1034) 0 := pairCut s h eq 459 1034 474485889 (by decide +kernel)
include s h eq in
private theorem c338 : Cut (present s) (2^847 ||| 2^1034) 0 := pairCut s h eq 847 1034 340924746 (by decide +kernel)
include s h eq in
private theorem c339 : Cut (present s) (2^916 ||| 2^1034) 0 := pairCut s h eq 916 1034 355473482 (by decide +kernel)
include s h eq in
private theorem c340 : Cut (present s) (2^1033 ||| 2^1034) 0 := pairCut s h eq 1033 1034 4718664 (by decide +kernel)
include s h eq in
private theorem c341 : Cut (present s) (2^1034 ||| 2^1060) 0 := pairCut s h eq 1060 1034 20971840 (by decide +kernel)
include s h eq in
private theorem c342 : Cut (present s) (2^801 ||| 2^1642) 0 := pairCut s h eq 801 1642 339941936 (by decide +kernel)
include s h eq in
private theorem c343 : Cut (present s) (2^803 ||| 2^1642) 0 := pairCut s h eq 803 1642 339941936 (by decide +kernel)
include s h eq in
private theorem c344 : Cut (present s) (2^1557 ||| 2^1559 ||| 2^1642) 0 := manyCut s h eq {1557,1559,1642} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c345 : Cut (present s) (2^1557 ||| 2^1571 ||| 2^1642) 0 := manyCut s h eq {1557,1571,1642} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c346 : Cut (present s) (2^1557 ||| 2^1595 ||| 2^1642) 0 := manyCut s h eq {1557,1595,1642} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c347 : Cut (present s) (2^1557 ||| 2^1607 ||| 2^1642) 0 := manyCut s h eq {1557,1607,1642} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c348 : Cut (present s) (2^1557 ||| 2^1619 ||| 2^1642) 0 := manyCut s h eq {1557,1619,1642} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c349 : Cut (present s) (2^1557 ||| 2^1631 ||| 2^1642) 0 := manyCut s h eq {1557,1631,1642} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c350 : Cut (present s) (2^1642 ||| 2^1643) 0 := pairCut s h eq 1643 1642 35652128 (by decide +kernel)
include s h eq in
private theorem c351 : Cut (present s) (2^1642 ||| 2^1649) 0 := pairCut s h eq 1649 1642 35652128 (by decide +kernel)
include s h eq in
private theorem c352 : Cut (present s) (2^1642 ||| 2^1655) 0 := pairCut s h eq 1655 1642 35652128 (by decide +kernel)
include s h eq in
private theorem c353 : Cut (present s) (2^1642 ||| 2^1667) 0 := pairCut s h eq 1667 1642 35652128 (by decide +kernel)
include s h eq in
private theorem c354 : Cut (present s) (2^1557 ||| 2^1642 ||| 2^1748) 0 := manyCut s h eq {1557,1642,1748} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c355 : Cut (present s) (2^1642 ||| 2^1829) 0 := pairCut s h eq 1829 1642 35652128 (by decide +kernel)
include s h eq in
private theorem c356 : Cut (present s) (2^405 ||| 2^1642) 0 := pairCut s h eq 405 1642 344136240 (by decide +kernel)
include s h eq in
private theorem c357 : Cut (present s) (2^939 ||| 2^1557) 0 := pairCut s h eq 939 1557 100668720 (by decide +kernel)
include s h eq in
private theorem c358 : Cut (present s) (2^405 ||| 2^509) 0 := pairCut s h eq 405 509 8454273 (by decide +kernel)
include s h eq in
private theorem c359 : Cut (present s) (2^417 ||| 2^509) 0 := pairCut s h eq 417 509 8454273 (by decide +kernel)
include s h eq in
private theorem c360 : Cut (present s) (2^429 ||| 2^509) 0 := pairCut s h eq 429 509 8454273 (by decide +kernel)
include s h eq in
private theorem c361 : Cut (present s) (2^450 ||| 2^509) 0 := pairCut s h eq 450 509 75502610 (by decide +kernel)
include s h eq in
private theorem c362 : Cut (present s) (2^459 ||| 2^509) 0 := pairCut s h eq 459 509 8454273 (by decide +kernel)
include s h eq in
private theorem c363 : Cut (present s) (2^462 ||| 2^509) 0 := pairCut s h eq 462 509 142611474 (by decide +kernel)
include s h eq in
private theorem c364 : Cut (present s) (2^465 ||| 2^509) 0 := pairCut s h eq 465 509 8454273 (by decide +kernel)
include s h eq in
private theorem c365 : Cut (present s) (2^474 ||| 2^509) 0 := pairCut s h eq 474 509 75502614 (by decide +kernel)
include s h eq in
private theorem c366 : Cut (present s) (2^489 ||| 2^509) 0 := pairCut s h eq 489 509 8454273 (by decide +kernel)
include s h eq in
private theorem c367 : Cut (present s) (2^501 ||| 2^509) 0 := pairCut s h eq 501 509 8454273 (by decide +kernel)
include s h eq in
private theorem c368 : Cut (present s) (2^507 ||| 2^509) 0 := pairCut s h eq 507 509 8454273 (by decide +kernel)
include s h eq in
private theorem c369 : Cut (present s) (2^509 ||| 2^510) 0 := pairCut s h eq 510 509 142617685 (by decide +kernel)
include s h eq in
private theorem c370 : Cut (present s) (2^509 ||| 2^513) 0 := pairCut s h eq 513 509 8454273 (by decide +kernel)
include s h eq in
private theorem c371 : Cut (present s) (2^509 ||| 2^555) 0 := pairCut s h eq 555 509 8454273 (by decide +kernel)
include s h eq in
private theorem c372 : Cut (present s) (2^509 ||| 2^594) 0 := pairCut s h eq 594 509 75502662 (by decide +kernel)
include s h eq in
private theorem c373 : Cut (present s) (2^509 ||| 2^648) 0 := pairCut s h eq 648 509 340333769 (by decide +kernel)
include s h eq in
private theorem c374 : Cut (present s) (2^509 ||| 2^678) 0 := pairCut s h eq 678 509 142611538 (by decide +kernel)
include s h eq in
private theorem c375 : Cut (present s) (2^509 ||| 2^696) 0 := pairCut s h eq 696 509 340339789 (by decide +kernel)
include s h eq in
private theorem c376 : Cut (present s) (2^405 ||| 2^515) 0 := pairCut s h eq 405 515 8454273 (by decide +kernel)
include s h eq in
private theorem c377 : Cut (present s) (2^417 ||| 2^515) 0 := pairCut s h eq 417 515 8454273 (by decide +kernel)
include s h eq in
private theorem c378 : Cut (present s) (2^429 ||| 2^515) 0 := pairCut s h eq 429 515 8454273 (by decide +kernel)
include s h eq in
private theorem c379 : Cut (present s) (2^427 ||| 2^450 ||| 2^515) 0 := manyCut s h eq {427,450,515} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c380 : Cut (present s) (2^459 ||| 2^515) 0 := pairCut s h eq 459 515 8454273 (by decide +kernel)
include s h eq in
private theorem c381 : Cut (present s) (2^427 ||| 2^462 ||| 2^515) 0 := manyCut s h eq {427,462,515} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c382 : Cut (present s) (2^465 ||| 2^515) 0 := pairCut s h eq 465 515 8454273 (by decide +kernel)
include s h eq in
private theorem c383 : Cut (present s) (2^489 ||| 2^515) 0 := pairCut s h eq 489 515 8454273 (by decide +kernel)
include s h eq in
private theorem c384 : Cut (present s) (2^501 ||| 2^515) 0 := pairCut s h eq 501 515 8454273 (by decide +kernel)
include s h eq in
private theorem c385 : Cut (present s) (2^507 ||| 2^515) 0 := pairCut s h eq 507 515 8454273 (by decide +kernel)
include s h eq in
private theorem c386 : Cut (present s) (2^510 ||| 2^515) 0 := pairCut s h eq 510 515 279580842 (by decide +kernel)
include s h eq in
private theorem c387 : Cut (present s) (2^513 ||| 2^515) 0 := pairCut s h eq 513 515 271257643 (by decide +kernel)
include s h eq in
private theorem c388 : Cut (present s) (2^515 ||| 2^555) 0 := pairCut s h eq 555 515 8454273 (by decide +kernel)
include s h eq in
private theorem c389 : Cut (present s) (2^515 ||| 2^594) 0 := pairCut s h eq 594 515 339940547 (by decide +kernel)
include s h eq in
private theorem c390 : Cut (present s) (2^515 ||| 2^648) 0 := pairCut s h eq 648 515 340333769 (by decide +kernel)
include s h eq in
private theorem c391 : Cut (present s) (2^696 ||| 2^1642) 0 := pairCut s h eq 696 1642 100668492 (by decide +kernel)
include s h eq in
private theorem c392 : Cut (present s) (2^680 ||| 2^855) 0 := pairCut s h eq 680 855 83891394 (by decide +kernel)
include s h eq in
private theorem c393 : Cut (present s) (2^832 ||| 2^855) 0 := pairCut s h eq 832 855 17039620 (by decide +kernel)
include s h eq in
private theorem c394 : Cut (present s) (2^680 ||| 2^891) 0 := pairCut s h eq 680 891 83891282 (by decide +kernel)
include s h eq in
private theorem c395 : Cut (present s) (2^826 ||| 2^891) 0 := pairCut s h eq 826 891 151000082 (by decide +kernel)
include s h eq in
private theorem c396 : Cut (present s) (2^847 ||| 2^891) 0 := pairCut s h eq 847 891 151000082 (by decide +kernel)
include s h eq in
private theorem c397 : Cut (present s) (2^850 ||| 2^891) 0 := pairCut s h eq 850 891 151000146 (by decide +kernel)
include s h eq in
private theorem c398 : Cut (present s) (2^891 ||| 2^892) 0 := pairCut s h eq 892 891 18874656 (by decide +kernel)
include s h eq in
private theorem c399 : Cut (present s) (2^891 ||| 2^898) 0 := pairCut s h eq 898 891 18874656 (by decide +kernel)
include s h eq in
private theorem c400 : Cut (present s) (2^891 ||| 2^916) 0 := pairCut s h eq 916 891 18874656 (by decide +kernel)
include s h eq in
private theorem c401 : Cut (present s) (2^891 ||| 2^940) 0 := pairCut s h eq 940 891 18874656 (by decide +kernel)
include s h eq in
private theorem c402 : Cut (present s) (2^891 ||| 2^1060) 0 := pairCut s h eq 1060 891 18874656 (by decide +kernel)
include s h eq in
private theorem c403 : Cut (present s) (2^515 ||| 2^893) 0 := pairCut s h eq 515 893 201333828 (by decide +kernel)
include s h eq in
private theorem c404 : Cut (present s) (2^680 ||| 2^893) 0 := pairCut s h eq 680 893 83891282 (by decide +kernel)
include s h eq in
private theorem c405 : Cut (present s) (2^826 ||| 2^893) 0 := pairCut s h eq 826 893 151000082 (by decide +kernel)
include s h eq in
private theorem c406 : Cut (present s) (2^847 ||| 2^893) 0 := pairCut s h eq 847 893 151000082 (by decide +kernel)
include s h eq in
private theorem c407 : Cut (present s) (2^850 ||| 2^893) 0 := pairCut s h eq 850 893 151000146 (by decide +kernel)
include s h eq in
private theorem c408 : Cut (present s) (2^892 ||| 2^893) 0 := pairCut s h eq 892 893 18874656 (by decide +kernel)
include s h eq in
private theorem c409 : Cut (present s) (2^893 ||| 2^898) 0 := pairCut s h eq 898 893 18874656 (by decide +kernel)
include s h eq in
private theorem c410 : Cut (present s) (2^893 ||| 2^916) 0 := pairCut s h eq 916 893 18874656 (by decide +kernel)
include s h eq in
private theorem c411 : Cut (present s) (2^893 ||| 2^940) 0 := pairCut s h eq 940 893 18874656 (by decide +kernel)
include s h eq in
private theorem c412 : Cut (present s) (2^893 ||| 2^1060) 0 := pairCut s h eq 1060 893 18874656 (by decide +kernel)
include s h eq in
private theorem c413 : Cut (present s) (2^459 ||| 2^893) 0 := pairCut s h eq 459 893 344529188 (by decide +kernel)
include s h eq in
private theorem c414 : Cut (present s) (2^843 ||| 2^844 ||| 2^893) 0 := manyCut s h eq {843,844,893} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c415 : Cut (present s) (2^855 ||| 2^893) 0 := pairCut s h eq 855 893 338433324 (by decide +kernel)
include s h eq in
private theorem c416 : Cut (present s) (2^891 ||| 2^893) 0 := pairCut s h eq 891 893 18874656 (by decide +kernel)
include s h eq in
private theorem c417 : Cut (present s) (2^464 ||| 2^941) 0 := pairCut s h eq 464 941 68163876 (by decide +kernel)
include s h eq in
private theorem c418 : Cut (present s) (2^843 ||| 2^941 ||| 2^1557) 0 := manyCut s h eq {843,941,1557} {3,4,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c419 : Cut (present s) (2^891 ||| 2^941) 0 := pairCut s h eq 891 941 18874656 (by decide +kernel)
include s h eq in
private theorem c420 : Cut (present s) (2^450 ||| 2^698) 0 := pairCut s h eq 450 698 75502610 (by decide +kernel)
include s h eq in
private theorem c421 : Cut (present s) (2^459 ||| 2^698) 0 := pairCut s h eq 459 698 75503817 (by decide +kernel)
include s h eq in
private theorem c422 : Cut (present s) (2^462 ||| 2^698) 0 := pairCut s h eq 462 698 142611474 (by decide +kernel)
include s h eq in
private theorem c423 : Cut (present s) (2^507 ||| 2^698) 0 := pairCut s h eq 507 698 348723401 (by decide +kernel)
include s h eq in
private theorem c424 : Cut (present s) (2^510 ||| 2^698) 0 := pairCut s h eq 510 698 142617621 (by decide +kernel)
include s h eq in
private theorem c425 : Cut (present s) (2^513 ||| 2^698) 0 := pairCut s h eq 513 698 71309513 (by decide +kernel)
include s h eq in
private theorem c426 : Cut (present s) (2^555 ||| 2^698) 0 := pairCut s h eq 555 698 75503817 (by decide +kernel)
include s h eq in
private theorem c427 : Cut (present s) (2^648 ||| 2^698) 0 := pairCut s h eq 648 698 4718664 (by decide +kernel)
include s h eq in
private theorem c428 : Cut (present s) (2^696 ||| 2^698) 0 := pairCut s h eq 696 698 4718664 (by decide +kernel)
include s h eq in
private theorem c429 : Cut (present s) (2^832 ||| 2^1625) 0 := pairCut s h eq 832 1625 438049320 (by decide +kernel)
include s h eq in
private theorem c430 : Cut (present s) (2^843 ||| 2^851) 0 := pairCut s h eq 851 843 83893314 (by decide +kernel)
include s h eq in
private theorem c431 : Cut (present s) (2^501 ||| 2^1625) 0 := pairCut s h eq 501 1625 67377688 (by decide +kernel)
include s h eq in
private theorem c432 : Cut (present s) (2^594 ||| 2^845) 0 := pairCut s h eq 594 845 83891270 (by decide +kernel)
include s h eq in
private theorem c433 : Cut (present s) (2^648 ||| 2^1625) 0 := pairCut s h eq 648 1625 340334168 (by decide +kernel)
include s h eq in
private theorem c434 : Cut (present s) (2^491 ||| 2^510) 0 := pairCut s h eq 491 510 75508821 (by decide +kernel)
include s h eq in
private theorem c435 : Cut (present s) (2^843 ||| 2^893 ||| 2^1033) 0 := manyCut s h eq {843,893,1033} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c436 : Cut (present s) (2^851 ||| 2^891) 0 := pairCut s h eq 851 891 83891282 (by decide +kernel)
include s h eq in
private theorem c437 : Cut (present s) (2^857 ||| 2^891) 0 := pairCut s h eq 857 891 338433324 (by decide +kernel)
include s h eq in
private theorem c438 : Cut (present s) (2^417 ||| 2^891) 0 := pairCut s h eq 417 891 340334884 (by decide +kernel)
include s h eq in
private theorem c439 : Cut (present s) (2^459 ||| 2^891) 0 := pairCut s h eq 459 891 344529188 (by decide +kernel)
include s h eq in
private theorem c440 : Cut (present s) (2^845 ||| 2^891 ||| 2^1033) 0 := manyCut s h eq {845,891,1033} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c441 : Cut (present s) (2^891 ||| 2^1747) 0 := pairCut s h eq 891 1747 422058562 (by decide +kernel)
include s h eq in
private theorem c442 : Cut (present s) (2^427 ||| 2^802 ||| 2^1557 ||| 2^1747) 0 := manyCut s h eq {427,802,1557,1747} {4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c443 : Cut (present s) (2^838 ||| 2^1747) 0 := pairCut s h eq 838 1747 67246664 (by decide +kernel)
include s h eq in
private theorem c444 : Cut (present s) (2^1557 ||| 2^1559 ||| 2^1747) 0 := manyCut s h eq {1557,1559,1747} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c445 : Cut (present s) (2^1571 ||| 2^1747) 0 := pairCut s h eq 1571 1747 71309898 (by decide +kernel)
include s h eq in
private theorem c446 : Cut (present s) (2^1557 ||| 2^1595 ||| 2^1747) 0 := manyCut s h eq {1557,1595,1747} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c447 : Cut (present s) (2^1601 ||| 2^1747) 0 := pairCut s h eq 1601 1747 167778378 (by decide +kernel)
include s h eq in
private theorem c448 : Cut (present s) (2^1557 ||| 2^1607 ||| 2^1747) 0 := manyCut s h eq {1557,1607,1747} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c449 : Cut (present s) (2^1619 ||| 2^1747) 0 := pairCut s h eq 1619 1747 71308882 (by decide +kernel)
include s h eq in
private theorem c450 : Cut (present s) (2^1557 ||| 2^1625 ||| 2^1747) 0 := manyCut s h eq {1557,1625,1747} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c451 : Cut (present s) (2^1631 ||| 2^1747) 0 := pairCut s h eq 1631 1747 71309898 (by decide +kernel)
include s h eq in
private theorem c452 : Cut (present s) (2^1649 ||| 2^1747) 0 := pairCut s h eq 1649 1747 371464266 (by decide +kernel)
include s h eq in
private theorem c453 : Cut (present s) (2^1557 ||| 2^1655 ||| 2^1747) 0 := manyCut s h eq {1557,1655,1747} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c454 : Cut (present s) (2^1747 ||| 2^1748) 0 := pairCut s h eq 1748 1747 4325442 (by decide +kernel)
include s h eq in
private theorem c455 : Cut (present s) (2^1747 ||| 2^1829) 0 := pairCut s h eq 1829 1747 37749312 (by decide +kernel)
include s h eq in
private theorem c456 : Cut (present s) (2^405 ||| 2^1747) 0 := pairCut s h eq 405 1747 474092673 (by decide +kernel)
include s h eq in
private theorem c457 : Cut (present s) (2^831 ||| 2^845 ||| 2^916) 0 := manyCut s h eq {831,845,916} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c458 : Cut (present s) (2^555 ||| 2^1747) 0 := pairCut s h eq 555 1747 100668561 (by decide +kernel)
include s h eq in
private theorem c459 : Cut (present s) (2^427 ||| 2^515 ||| 2^1569) 0 := manyCut s h eq {427,515,1569} {0,1,3} {0} 1 (by decide +kernel)
include s h eq in
private theorem c460 : Cut (present s) (2^801 ||| 2^1569) 0 := pairCut s h eq 801 1569 271847476 (by decide +kernel)
include s h eq in
private theorem c461 : Cut (present s) (2^891 ||| 2^1569) 0 := pairCut s h eq 891 1569 407442724 (by decide +kernel)
include s h eq in
private theorem c462 : Cut (present s) (2^1032 ||| 2^1569) 0 := pairCut s h eq 1032 1569 340401736 (by decide +kernel)
include s h eq in
private theorem c463 : Cut (present s) (2^1569 ||| 2^1570) 0 := pairCut s h eq 1570 1569 271847476 (by decide +kernel)
include s h eq in
private theorem c464 : Cut (present s) (2^1569 ||| 2^1571) 0 := pairCut s h eq 1571 1569 271847476 (by decide +kernel)
include s h eq in
private theorem c465 : Cut (present s) (2^405 ||| 2^1569) 0 := pairCut s h eq 405 1569 344136264 (by decide +kernel)
include s h eq in
private theorem c466 : Cut (present s) (2^1569 ||| 2^1747) 0 := pairCut s h eq 1747 1569 340399690 (by decide +kernel)
include s h eq in
private theorem c467 : Cut (present s) (2^1558 ||| 2^1559 ||| 2^1569) 0 := manyCut s h eq {1558,1559,1569} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c468 : Cut (present s) (2^1558 ||| 2^1569 ||| 2^1607) 0 := manyCut s h eq {1558,1569,1607} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c469 : Cut (present s) (2^1569 ||| 2^1631) 0 := pairCut s h eq 1631 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c470 : Cut (present s) (2^1569 ||| 2^1655) 0 := pairCut s h eq 1655 1569 167777332 (by decide +kernel)
include s h eq in
private theorem c471 : Cut (present s) (2^1559 ||| 2^1569 ||| 2^1642) 0 := manyCut s h eq {1559,1569,1642} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c472 : Cut (present s) (2^1569 ||| 2^1607 ||| 2^1642) 0 := manyCut s h eq {1569,1607,1642} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c473 : Cut (present s) (2^698 ||| 2^851) 0 := pairCut s h eq 698 851 340334866 (by decide +kernel)
include s h eq in
private theorem c474 : Cut (present s) (2^1558 ||| 2^1569 ||| 2^1595) 0 := manyCut s h eq {1558,1569,1595} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c475 : Cut (present s) (2^1569 ||| 2^1619) 0 := pairCut s h eq 1619 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c476 : Cut (present s) (2^1569 ||| 2^1649) 0 := pairCut s h eq 1649 1569 167777316 (by decide +kernel)
include s h eq in
private theorem c477 : Cut (present s) (2^1558 ||| 2^1569 ||| 2^1748) 0 := manyCut s h eq {1558,1569,1748} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c478 : Cut (present s) (2^501 ||| 2^1569) 0 := pairCut s h eq 501 1569 201331764 (by decide +kernel)
include s h eq in
private theorem c479 : Cut (present s) (2^555 ||| 2^1569) 0 := pairCut s h eq 555 1569 100668468 (by decide +kernel)
include s h eq in
private theorem c480 : Cut (present s) (2^850 ||| 2^1034) 0 := pairCut s h eq 850 1034 71309642 (by decide +kernel)
include s h eq in
private theorem c481 : Cut (present s) (2^1569 ||| 2^1595 ||| 2^1642) 0 := manyCut s h eq {1569,1595,1642} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c482 : Cut (present s) (2^1569 ||| 2^1642 ||| 2^1748) 0 := manyCut s h eq {1569,1642,1748} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c483 : Cut (present s) (2^427 ||| 2^1790) 0 := pairCut s h eq 1790 427 75503152 (by decide +kernel)
include s h eq in
private theorem c484 : Cut (present s) (2^801 ||| 2^1641) 0 := pairCut s h eq 801 1641 339941936 (by decide +kernel)
include s h eq in
private theorem c485 : Cut (present s) (2^803 ||| 2^1641) 0 := pairCut s h eq 803 1641 339941936 (by decide +kernel)
include s h eq in
private theorem c486 : Cut (present s) (2^1641 ||| 2^1642) 0 := pairCut s h eq 1642 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c487 : Cut (present s) (2^405 ||| 2^1641) 0 := pairCut s h eq 405 1641 344136240 (by decide +kernel)
include s h eq in
private theorem c488 : Cut (present s) (2^1558 ||| 2^1559 ||| 2^1641) 0 := manyCut s h eq {1558,1559,1641} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c489 : Cut (present s) (2^1558 ||| 2^1571 ||| 2^1641) 0 := manyCut s h eq {1558,1571,1641} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c490 : Cut (present s) (2^1558 ||| 2^1595 ||| 2^1641) 0 := manyCut s h eq {1558,1595,1641} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c491 : Cut (present s) (2^1558 ||| 2^1607 ||| 2^1641) 0 := manyCut s h eq {1558,1607,1641} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c492 : Cut (present s) (2^1558 ||| 2^1619 ||| 2^1641) 0 := manyCut s h eq {1558,1619,1641} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c493 : Cut (present s) (2^1558 ||| 2^1631 ||| 2^1641) 0 := manyCut s h eq {1558,1631,1641} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c494 : Cut (present s) (2^1641 ||| 2^1643) 0 := pairCut s h eq 1643 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c495 : Cut (present s) (2^1641 ||| 2^1649) 0 := pairCut s h eq 1649 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c496 : Cut (present s) (2^1641 ||| 2^1655) 0 := pairCut s h eq 1655 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c497 : Cut (present s) (2^1641 ||| 2^1667) 0 := pairCut s h eq 1667 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c498 : Cut (present s) (2^1558 ||| 2^1641 ||| 2^1748) 0 := manyCut s h eq {1558,1641,1748} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c499 : Cut (present s) (2^1641 ||| 2^1829) 0 := pairCut s h eq 1829 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c500 : Cut (present s) (2^555 ||| 2^1641) 0 := pairCut s h eq 555 1641 100671024 (by decide +kernel)
include s h eq in
private theorem c501 : Cut (present s) (2^696 ||| 2^1641) 0 := pairCut s h eq 696 1641 100668492 (by decide +kernel)
include s h eq in
private theorem c502 : Cut (present s) (2^491 ||| 2^507) 0 := pairCut s h eq 491 507 8454273 (by decide +kernel)
include s h eq in
private theorem c503 : Cut (present s) (2^1032 ||| 2^1641) 0 := pairCut s h eq 1032 1641 100668744 (by decide +kernel)
include s h eq in
private theorem c504 : Cut (present s) (2^1559 ||| 2^1570 ||| 2^1641) 0 := manyCut s h eq {1559,1570,1641} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c505 : Cut (present s) (2^1570 ||| 2^1595 ||| 2^1641) 0 := manyCut s h eq {1570,1595,1641} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c506 : Cut (present s) (2^1570 ||| 2^1607 ||| 2^1641) 0 := manyCut s h eq {1570,1607,1641} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c507 : Cut (present s) (2^1570 ||| 2^1641 ||| 2^1748) 0 := manyCut s h eq {1570,1641,1748} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c508 : Cut (present s) (2^1559 ||| 2^1641 ||| 2^1747) 0 := manyCut s h eq {1559,1641,1747} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c509 : Cut (present s) (2^1595 ||| 2^1641 ||| 2^1747) 0 := manyCut s h eq {1595,1641,1747} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c510 : Cut (present s) (2^1607 ||| 2^1641 ||| 2^1747) 0 := manyCut s h eq {1607,1641,1747} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c511 : Cut (present s) (2^501 ||| 2^1747) 0 := pairCut s h eq 501 1747 67377736 (by decide +kernel)
include s h eq in
private theorem c512 : Cut (present s) (2^893 ||| 2^1747) 0 := pairCut s h eq 893 1747 422058562 (by decide +kernel)
include s h eq in
private theorem c513 : Cut (present s) (2^801 ||| 2^1746) 0 := pairCut s h eq 801 1746 71310658 (by decide +kernel)
include s h eq in
private theorem c514 : Cut (present s) (2^831 ||| 2^1746) 0 := pairCut s h eq 831 1746 151001162 (by decide +kernel)
include s h eq in
private theorem c515 : Cut (present s) (2^843 ||| 2^1746) 0 := pairCut s h eq 843 1746 151001666 (by decide +kernel)
include s h eq in
private theorem c516 : Cut (present s) (2^849 ||| 2^1746) 0 := pairCut s h eq 849 1746 67247426 (by decide +kernel)
include s h eq in
private theorem c517 : Cut (present s) (2^855 ||| 2^1746) 0 := pairCut s h eq 855 1746 67377730 (by decide +kernel)
include s h eq in
private theorem c518 : Cut (present s) (2^891 ||| 2^1746) 0 := pairCut s h eq 891 1746 151001666 (by decide +kernel)
include s h eq in
private theorem c519 : Cut (present s) (2^939 ||| 2^1746) 0 := pairCut s h eq 939 1746 100668720 (by decide +kernel)
include s h eq in
private theorem c520 : Cut (present s) (2^1032 ||| 2^1746) 0 := pairCut s h eq 1032 1746 71310658 (by decide +kernel)
include s h eq in
private theorem c521 : Cut (present s) (2^463 ||| 2^464) 0 := pairCut s h eq 464 463 68162706 (by decide +kernel)
include s h eq in
private theorem c522 : Cut (present s) (2^463 ||| 2^509) 0 := pairCut s h eq 509 463 75503634 (by decide +kernel)
include s h eq in
private theorem c523 : Cut (present s) (2^463 ||| 2^698) 0 := pairCut s h eq 698 463 75503634 (by decide +kernel)
include s h eq in
private theorem c524 : Cut (present s) (2^463 ||| 2^831) 0 := pairCut s h eq 831 463 135271716 (by decide +kernel)
include s h eq in
private theorem c525 : Cut (present s) (2^463 ||| 2^849) 0 := pairCut s h eq 849 463 67247122 (by decide +kernel)
include s h eq in
private theorem c526 : Cut (present s) (2^463 ||| 2^855) 0 := pairCut s h eq 855 463 135271716 (by decide +kernel)
include s h eq in
private theorem c527 : Cut (present s) (2^463 ||| 2^939) 0 := pairCut s h eq 939 463 135271716 (by decide +kernel)
include s h eq in
private theorem c528 : Cut (present s) (2^463 ||| 2^833) 0 := pairCut s h eq 833 463 75502884 (by decide +kernel)
include s h eq in
private theorem c529 : Cut (present s) (2^463 ||| 2^851) 0 := pairCut s h eq 851 463 67247122 (by decide +kernel)
include s h eq in
private theorem c530 : Cut (present s) (2^463 ||| 2^857) 0 := pairCut s h eq 857 463 75502884 (by decide +kernel)
include s h eq in
private theorem c531 : Cut (present s) (2^463 ||| 2^941) 0 := pairCut s h eq 941 463 135271716 (by decide +kernel)
include s h eq in
private theorem c532 : Cut (present s) (2^463 ||| 2^808) 0 := pairCut s h eq 808 463 470554642 (by decide +kernel)
include s h eq in
private theorem c533 : Cut (present s) (2^463 ||| 2^826) 0 := pairCut s h eq 826 463 67247122 (by decide +kernel)
include s h eq in
private theorem c534 : Cut (present s) (2^463 ||| 2^1577) 0 := pairCut s h eq 1577 463 67639314 (by decide +kernel)
include s h eq in
private theorem c535 : Cut (present s) (2^417 ||| 2^463) 0 := pairCut s h eq 417 463 142611521 (by decide +kernel)
include s h eq in
private theorem c536 : Cut (present s) (2^429 ||| 2^463) 0 := pairCut s h eq 429 463 75502661 (by decide +kernel)
include s h eq in
private theorem c537 : Cut (present s) (2^450 ||| 2^463) 0 := pairCut s h eq 450 463 68162706 (by decide +kernel)
include s h eq in
private theorem c538 : Cut (present s) (2^462 ||| 2^463) 0 := pairCut s h eq 462 463 68163730 (by decide +kernel)
include s h eq in
private theorem c539 : Cut (present s) (2^463 ||| 2^465) 0 := pairCut s h eq 465 463 68162707 (by decide +kernel)
include s h eq in
private theorem c540 : Cut (present s) (2^801 ||| 2^803) 0 := pairCut s h eq 803 801 271847476 (by decide +kernel)
include s h eq in
private theorem c541 : Cut (present s) (2^801 ||| 2^802) 0 := pairCut s h eq 802 801 271847476 (by decide +kernel)
include s h eq in
private theorem c542 : Cut (present s) (2^801 ||| 2^814) 0 := pairCut s h eq 814 801 16908546 (by decide +kernel)
include s h eq in
private theorem c543 : Cut (present s) (2^801 ||| 2^1571) 0 := pairCut s h eq 1571 801 271847476 (by decide +kernel)
include s h eq in
private theorem c544 : Cut (present s) (2^801 ||| 2^1605) 0 := pairCut s h eq 1605 801 407049776 (by decide +kernel)
include s h eq in
private theorem c545 : Cut (present s) (2^680 ||| 2^832) 0 := pairCut s h eq 680 832 83891394 (by decide +kernel)
include s h eq in
private theorem c546 : Cut (present s) (2^698 ||| 2^832) 0 := pairCut s h eq 698 832 142611656 (by decide +kernel)
include s h eq in
private theorem c547 : Cut (present s) (2^832 ||| 2^1582) 0 := pairCut s h eq 1582 832 201332296 (by decide +kernel)
include s h eq in
private theorem c548 : Cut (present s) (2^832 ||| 2^1600) 0 := pairCut s h eq 1600 832 201333792 (by decide +kernel)
include s h eq in
private theorem c549 : Cut (present s) (2^832 ||| 2^1606) 0 := pairCut s h eq 1606 832 68164768 (by decide +kernel)
include s h eq in
private theorem c550 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1580) 0 := manyCut s h eq {1557,1558,1580} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c551 : Cut (present s) (2^463 ||| 2^1595) 0 := pairCut s h eq 1595 463 68164626 (by decide +kernel)
include s h eq in
private theorem c552 : Cut (present s) (2^463 ||| 2^1619) 0 := pairCut s h eq 1619 463 68163098 (by decide +kernel)
include s h eq in
private theorem c553 : Cut (present s) (2^463 ||| 2^1631) 0 := pairCut s h eq 1631 463 67638810 (by decide +kernel)
include s h eq in
private theorem c554 : Cut (present s) (2^801 ||| 2^1655) 0 := pairCut s h eq 1655 801 83891252 (by decide +kernel)
include s h eq in
private theorem c555 : Cut (present s) (2^832 ||| 2^1667) 0 := pairCut s h eq 1667 832 304747050 (by decide +kernel)
include s h eq in
private theorem c556 : Cut (present s) (2^832 ||| 2^1748) 0 := pairCut s h eq 1748 832 83891274 (by decide +kernel)
include s h eq in
private theorem c557 : Cut (present s) (2^459 ||| 2^801) 0 := pairCut s h eq 459 801 344529218 (by decide +kernel)
include s h eq in
private theorem c558 : Cut (present s) (2^512 ||| 2^1667) 0 := pairCut s h eq 1667 512 304747050 (by decide +kernel)
include s h eq in
private theorem c559 : Cut (present s) (2^1060 ||| 2^1606) 0 := pairCut s h eq 1606 1060 407049746 (by decide +kernel)
include s h eq in
private theorem c560 : Cut (present s) (2^428 ||| 2^1582) 0 := pairCut s h eq 1582 428 67640332 (by decide +kernel)
include s h eq in
private theorem c561 : Cut (present s) (2^428 ||| 2^1600) 0 := pairCut s h eq 1600 428 75503152 (by decide +kernel)
include s h eq in
private theorem c562 : Cut (present s) (2^428 ||| 2^1606) 0 := pairCut s h eq 1606 428 75503152 (by decide +kernel)
include s h eq in
private theorem c563 : Cut (present s) (2^428 ||| 2^1654) 0 := pairCut s h eq 1654 428 134485552 (by decide +kernel)
include s h eq in
private theorem c564 : Cut (present s) (2^405 ||| 2^491) 0 := pairCut s h eq 405 491 8454273 (by decide +kernel)
include s h eq in
private theorem c565 : Cut (present s) (2^417 ||| 2^491) 0 := pairCut s h eq 417 491 8454273 (by decide +kernel)
include s h eq in
private theorem c566 : Cut (present s) (2^426 ||| 2^491) 0 := pairCut s h eq 426 491 142611468 (by decide +kernel)
include s h eq in
private theorem c567 : Cut (present s) (2^429 ||| 2^491) 0 := pairCut s h eq 429 491 8454273 (by decide +kernel)
include s h eq in
private theorem c568 : Cut (present s) (2^459 ||| 2^491) 0 := pairCut s h eq 459 491 8454273 (by decide +kernel)
include s h eq in
private theorem c569 : Cut (present s) (2^465 ||| 2^491) 0 := pairCut s h eq 465 491 8454273 (by decide +kernel)
include s h eq in
private theorem c570 : Cut (present s) (2^468 ||| 2^491) 0 := pairCut s h eq 468 491 75502604 (by decide +kernel)
include s h eq in
private theorem c571 : Cut (present s) (2^474 ||| 2^491) 0 := pairCut s h eq 474 491 75502620 (by decide +kernel)
include s h eq in
private theorem c572 : Cut (present s) (2^489 ||| 2^491) 0 := pairCut s h eq 489 491 8454273 (by decide +kernel)
include s h eq in
private theorem c573 : Cut (present s) (2^491 ||| 2^501) 0 := pairCut s h eq 501 491 8454273 (by decide +kernel)
include s h eq in
private theorem c574 : Cut (present s) (2^491 ||| 2^513) 0 := pairCut s h eq 513 491 8454273 (by decide +kernel)
include s h eq in
private theorem c575 : Cut (present s) (2^491 ||| 2^555) 0 := pairCut s h eq 555 491 8454273 (by decide +kernel)
include s h eq in
private theorem c576 : Cut (present s) (2^491 ||| 2^594) 0 := pairCut s h eq 594 491 339940547 (by decide +kernel)
include s h eq in
private theorem c577 : Cut (present s) (2^491 ||| 2^648) 0 := pairCut s h eq 648 491 75502680 (by decide +kernel)
include s h eq in
private theorem c578 : Cut (present s) (2^491 ||| 2^678) 0 := pairCut s h eq 678 491 339946579 (by decide +kernel)
include s h eq in
private theorem c579 : Cut (present s) (2^463 ||| 2^512 ||| 2^801 ||| 2^1580) 0 := manyCut s h eq {463,512,801,1580} {1,3} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c580 : Cut (present s) (2^405 ||| 2^463 ||| 2^512) 0 := manyCut s h eq {405,463,512} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c581 : Cut (present s) (2^426 ||| 2^463 ||| 2^512) 0 := manyCut s h eq {426,463,512} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c582 : Cut (present s) (2^555 ||| 2^801) 0 := pairCut s h eq 555 801 201331764 (by decide +kernel)
include s h eq in
private theorem c583 : Cut (present s) (2^648 ||| 2^1557) 0 := pairCut s h eq 648 1557 100668504 (by decide +kernel)
include s h eq in
private theorem c584 : Cut (present s) (2^428 ||| 2^1599) 0 := pairCut s h eq 428 1599 67377712 (by decide +kernel)
include s h eq in
private theorem c585 : Cut (present s) (2^405 ||| 2^1599) 0 := pairCut s h eq 405 1599 344267312 (by decide +kernel)
include s h eq in
private theorem c586 : Cut (present s) (2^417 ||| 2^1599) 0 := pairCut s h eq 417 1599 478222896 (by decide +kernel)
include s h eq in
private theorem c587 : Cut (present s) (2^426 ||| 2^1599) 0 := pairCut s h eq 426 1599 67377712 (by decide +kernel)
include s h eq in
private theorem c588 : Cut (present s) (2^429 ||| 2^1599) 0 := pairCut s h eq 429 1599 67377712 (by decide +kernel)
include s h eq in
private theorem c589 : Cut (present s) (2^512 ||| 2^832 ||| 2^1599) 0 := manyCut s h eq {512,832,1599} {1,3,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c590 : Cut (present s) (2^555 ||| 2^1599) 0 := pairCut s h eq 555 1599 68165168 (by decide +kernel)
include s h eq in
private theorem c591 : Cut (present s) (2^648 ||| 2^1599) 0 := pairCut s h eq 648 1599 100668616 (by decide +kernel)
include s h eq in
private theorem c592 : Cut (present s) (2^801 ||| 2^1653) 0 := pairCut s h eq 1653 801 83891252 (by decide +kernel)
include s h eq in
private theorem c593 : Cut (present s) (2^801 ||| 2^844 ||| 2^893) 0 := manyCut s h eq {801,844,893} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c594 : Cut (present s) (2^801 ||| 2^856 ||| 2^893) 0 := manyCut s h eq {801,856,893} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c595 : Cut (present s) (2^463 ||| 2^1021) 0 := pairCut s h eq 1021 463 75502884 (by decide +kernel)
include s h eq in
private theorem c596 : Cut (present s) (2^801 ||| 2^893 ||| 2^1033) 0 := manyCut s h eq {801,893,1033} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c597 : Cut (present s) (2^832 ||| 2^1746) 0 := pairCut s h eq 1746 832 83891274 (by decide +kernel)
include s h eq in
private theorem c598 : Cut (present s) (2^1558 ||| 2^1581) 0 := pairCut s h eq 1581 1558 100670536 (by decide +kernel)
include s h eq in
private theorem c599 : Cut (present s) (2^428 ||| 2^1581) 0 := pairCut s h eq 1581 428 67640332 (by decide +kernel)
include s h eq in
private theorem c600 : Cut (present s) (2^428 ||| 2^1605) 0 := pairCut s h eq 1605 428 134485552 (by decide +kernel)
include s h eq in
private theorem c601 : Cut (present s) (2^428 ||| 2^1653) 0 := pairCut s h eq 1653 428 134485552 (by decide +kernel)
include s h eq in
private theorem c602 : Cut (present s) (2^405 ||| 2^428 ||| 2^463) 0 := manyCut s h eq {405,428,463} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c603 : Cut (present s) (2^417 ||| 2^428) 0 := pairCut s h eq 417 428 142611521 (by decide +kernel)
include s h eq in
private theorem c604 : Cut (present s) (2^426 ||| 2^428) 0 := pairCut s h eq 426 428 67377292 (by decide +kernel)
include s h eq in
private theorem c605 : Cut (present s) (2^428 ||| 2^429) 0 := pairCut s h eq 429 428 67376269 (by decide +kernel)
include s h eq in
private theorem c606 : Cut (present s) (2^428 ||| 2^459 ||| 2^463) 0 := manyCut s h eq {428,459,463} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c607 : Cut (present s) (2^428 ||| 2^465) 0 := pairCut s h eq 465 428 75502673 (by decide +kernel)
include s h eq in
private theorem c608 : Cut (present s) (2^428 ||| 2^468) 0 := pairCut s h eq 468 428 67376268 (by decide +kernel)
include s h eq in
private theorem c609 : Cut (present s) (2^428 ||| 2^474) 0 := pairCut s h eq 474 428 67376270 (by decide +kernel)
include s h eq in
private theorem c610 : Cut (present s) (2^428 ||| 2^489) 0 := pairCut s h eq 489 428 142612492 (by decide +kernel)
include s h eq in
private theorem c611 : Cut (present s) (2^463 ||| 2^501) 0 := pairCut s h eq 501 463 75502884 (by decide +kernel)
include s h eq in
private theorem c612 : Cut (present s) (2^463 ||| 2^507) 0 := pairCut s h eq 507 463 142612498 (by decide +kernel)
include s h eq in
private theorem c613 : Cut (present s) (2^428 ||| 2^463 ||| 2^510) 0 := manyCut s h eq {428,463,510} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c614 : Cut (present s) (2^428 ||| 2^463 ||| 2^513) 0 := manyCut s h eq {428,463,513} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c615 : Cut (present s) (2^428 ||| 2^555) 0 := pairCut s h eq 555 428 75503152 (by decide +kernel)
include s h eq in
private theorem c616 : Cut (present s) (2^428 ||| 2^594) 0 := pairCut s h eq 594 428 340137158 (by decide +kernel)
include s h eq in
private theorem c617 : Cut (present s) (2^463 ||| 2^648) 0 := pairCut s h eq 648 463 341316824 (by decide +kernel)
include s h eq in
private theorem c618 : Cut (present s) (2^428 ||| 2^678) 0 := pairCut s h eq 678 428 142612492 (by decide +kernel)
include s h eq in
private theorem c619 : Cut (present s) (2^463 ||| 2^696) 0 := pairCut s h eq 696 463 142612498 (by decide +kernel)
include s h eq in
private theorem c620 : Cut (present s) (2^459 ||| 2^463 ||| 2^512) 0 := manyCut s h eq {459,463,512} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c621 : Cut (present s) (2^463 ||| 2^468 ||| 2^512) 0 := manyCut s h eq {463,468,512} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c622 : Cut (present s) (2^463 ||| 2^512 ||| 2^555) 0 := manyCut s h eq {463,512,555} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c623 : Cut (present s) (2^515 ||| 2^803) 0 := pairCut s h eq 803 515 336272449 (by decide +kernel)
include s h eq in
private theorem c624 : Cut (present s) (2^515 ||| 2^1571) 0 := pairCut s h eq 1571 515 336272449 (by decide +kernel)
include s h eq in
private theorem c625 : Cut (present s) (2^426 ||| 2^463 ||| 2^515) 0 := manyCut s h eq {426,463,515} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c626 : Cut (present s) (2^463 ||| 2^468 ||| 2^515) 0 := manyCut s h eq {463,468,515} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c627 : Cut (present s) (2^463 ||| 2^474) 0 := pairCut s h eq 474 463 68162714 (by decide +kernel)
include s h eq in
private theorem c628 : Cut (present s) (2^463 ||| 2^515 ||| 2^678) 0 := manyCut s h eq {463,515,678} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c629 : Cut (present s) (2^891 ||| 2^1571) 0 := pairCut s h eq 1571 891 340334884 (by decide +kernel)
include s h eq in
private theorem c630 : Cut (present s) (2^465 ||| 2^891) 0 := pairCut s h eq 465 891 201331794 (by decide +kernel)
include s h eq in
private theorem c631 : Cut (present s) (2^680 ||| 2^803) 0 := pairCut s h eq 680 803 339942722 (by decide +kernel)
include s h eq in
private theorem c632 : Cut (present s) (2^802 ||| 2^803) 0 := pairCut s h eq 802 803 271847476 (by decide +kernel)
include s h eq in
private theorem c633 : Cut (present s) (2^803 ||| 2^814) 0 := pairCut s h eq 814 803 16908546 (by decide +kernel)
include s h eq in
private theorem c634 : Cut (present s) (2^803 ||| 2^844 ||| 2^891) 0 := manyCut s h eq {803,844,891} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c635 : Cut (present s) (2^803 ||| 2^847) 0 := pairCut s h eq 847 803 16908546 (by decide +kernel)
include s h eq in
private theorem c636 : Cut (present s) (2^803 ||| 2^850) 0 := pairCut s h eq 850 803 16908546 (by decide +kernel)
include s h eq in
private theorem c637 : Cut (present s) (2^803 ||| 2^856 ||| 2^891) 0 := manyCut s h eq {803,856,891} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c638 : Cut (present s) (2^803 ||| 2^916) 0 := pairCut s h eq 916 803 151000112 (by decide +kernel)
include s h eq in
private theorem c639 : Cut (present s) (2^803 ||| 2^940) 0 := pairCut s h eq 940 803 151000116 (by decide +kernel)
include s h eq in
private theorem c640 : Cut (present s) (2^803 ||| 2^891 ||| 2^1033) 0 := manyCut s h eq {803,891,1033} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c641 : Cut (present s) (2^803 ||| 2^1605) 0 := pairCut s h eq 1605 803 407049776 (by decide +kernel)
include s h eq in
private theorem c642 : Cut (present s) (2^803 ||| 2^1653) 0 := pairCut s h eq 1653 803 83891252 (by decide +kernel)
include s h eq in
private theorem c643 : Cut (present s) (2^803 ||| 2^1655) 0 := pairCut s h eq 1655 803 83891252 (by decide +kernel)
include s h eq in
private theorem c644 : Cut (present s) (2^459 ||| 2^803) 0 := pairCut s h eq 459 803 344529218 (by decide +kernel)
include s h eq in
private theorem c645 : Cut (present s) (2^468 ||| 2^832 ||| 2^1599) 0 := manyCut s h eq {468,832,1599} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c646 : Cut (present s) (2^802 ||| 2^845 ||| 2^891) 0 := manyCut s h eq {802,845,891} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c647 : Cut (present s) (2^463 ||| 2^838) 0 := pairCut s h eq 838 463 67247122 (by decide +kernel)
include s h eq in
private theorem c648 : Cut (present s) (2^463 ||| 2^862) 0 := pairCut s h eq 862 463 67247122 (by decide +kernel)
include s h eq in
private theorem c649 : Cut (present s) (2^474 ||| 2^891) 0 := pairCut s h eq 474 891 470553622 (by decide +kernel)
include s h eq in
private theorem c650 : Cut (present s) (2^515 ||| 2^1643) 0 := pairCut s h eq 515 1643 201333840 (by decide +kernel)
include s h eq in
private theorem c651 : Cut (present s) (2^501 ||| 2^891) 0 := pairCut s h eq 501 891 83893540 (by decide +kernel)
include s h eq in
private theorem c652 : Cut (present s) (2^594 ||| 2^790) 0 := pairCut s h eq 594 790 339940678 (by decide +kernel)
include s h eq in
private theorem c653 : Cut (present s) (2^648 ||| 2^1643) 0 := pairCut s h eq 648 1643 100668504 (by decide +kernel)
include s h eq in
private theorem c654 : Cut (present s) (2^515 ||| 2^1667) 0 := pairCut s h eq 515 1667 271257643 (by decide +kernel)
include s h eq in
private theorem c655 : Cut (present s) (2^463 ||| 2^1654) 0 := pairCut s h eq 1654 463 470947364 (by decide +kernel)
include s h eq in
private theorem c656 : Cut (present s) (2^507 ||| 2^891) 0 := pairCut s h eq 507 891 201333764 (by decide +kernel)
include s h eq in
private theorem c657 : Cut (present s) (2^513 ||| 2^891) 0 := pairCut s h eq 513 891 201333828 (by decide +kernel)
include s h eq in
private theorem c658 : Cut (present s) (2^696 ||| 2^832) 0 := pairCut s h eq 696 832 142612040 (by decide +kernel)
include s h eq in
private theorem c659 : Cut (present s) (2^405 ||| 2^1605) 0 := pairCut s h eq 405 1605 336009776 (by decide +kernel)
include s h eq in
private theorem c660 : Cut (present s) (2^515 ||| 2^832 ||| 2^1599) 0 := manyCut s h eq {515,832,1599} {1,3,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c661 : Cut (present s) (2^844 ||| 2^891 ||| 2^1034) 0 := manyCut s h eq {844,891,1034} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c662 : Cut (present s) (2^856 ||| 2^891 ||| 2^1034) 0 := manyCut s h eq {856,891,1034} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c663 : Cut (present s) (2^803 ||| 2^1032) 0 := pairCut s h eq 803 1032 71309642 (by decide +kernel)
include s h eq in
private theorem c664 : Cut (present s) (2^1032 ||| 2^1581) 0 := pairCut s h eq 1581 1032 67640904 (by decide +kernel)
include s h eq in
private theorem c665 : Cut (present s) (2^1032 ||| 2^1599) 0 := pairCut s h eq 1599 1032 167778378 (by decide +kernel)
include s h eq in
private theorem c666 : Cut (present s) (2^1032 ||| 2^1605) 0 := pairCut s h eq 1605 1032 68163912 (by decide +kernel)
include s h eq in
private theorem c667 : Cut (present s) (2^1032 ||| 2^1653) 0 := pairCut s h eq 1653 1032 83891748 (by decide +kernel)
include s h eq in
private theorem c668 : Cut (present s) (2^428 ||| 2^490) 0 := pairCut s h eq 428 490 75502604 (by decide +kernel)
include s h eq in
private theorem c669 : Cut (present s) (2^490 ||| 2^491) 0 := pairCut s h eq 491 490 8454273 (by decide +kernel)
include s h eq in
private theorem c670 : Cut (present s) (2^490 ||| 2^509) 0 := pairCut s h eq 509 490 8454273 (by decide +kernel)
include s h eq in
private theorem c671 : Cut (present s) (2^490 ||| 2^512) 0 := pairCut s h eq 512 490 142617685 (by decide +kernel)
include s h eq in
private theorem c672 : Cut (present s) (2^490 ||| 2^515) 0 := pairCut s h eq 515 490 8454273 (by decide +kernel)
include s h eq in
private theorem c673 : Cut (present s) (2^490 ||| 2^680) 0 := pairCut s h eq 680 490 339940547 (by decide +kernel)
include s h eq in
private theorem c674 : Cut (present s) (2^490 ||| 2^698) 0 := pairCut s h eq 698 490 75502668 (by decide +kernel)
include s h eq in
private theorem c675 : Cut (present s) (2^405 ||| 2^490) 0 := pairCut s h eq 405 490 8454273 (by decide +kernel)
include s h eq in
private theorem c676 : Cut (present s) (2^426 ||| 2^490) 0 := pairCut s h eq 426 490 142611468 (by decide +kernel)
include s h eq in
private theorem c677 : Cut (present s) (2^490 ||| 2^1581) 0 := pairCut s h eq 1581 490 411243596 (by decide +kernel)
include s h eq in
private theorem c678 : Cut (present s) (2^459 ||| 2^490) 0 := pairCut s h eq 459 490 8454273 (by decide +kernel)
include s h eq in
private theorem c679 : Cut (present s) (2^468 ||| 2^490) 0 := pairCut s h eq 468 490 75502604 (by decide +kernel)
include s h eq in
private theorem c680 : Cut (present s) (2^489 ||| 2^490) 0 := pairCut s h eq 489 490 8454273 (by decide +kernel)
include s h eq in
private theorem c681 : Cut (present s) (2^490 ||| 2^510) 0 := pairCut s h eq 510 490 142617685 (by decide +kernel)
include s h eq in
private theorem c682 : Cut (present s) (2^490 ||| 2^513) 0 := pairCut s h eq 513 490 8454273 (by decide +kernel)
include s h eq in
private theorem c683 : Cut (present s) (2^490 ||| 2^555) 0 := pairCut s h eq 555 490 8454273 (by decide +kernel)
include s h eq in
private theorem c684 : Cut (present s) (2^490 ||| 2^594) 0 := pairCut s h eq 594 490 339940547 (by decide +kernel)
include s h eq in
private theorem c685 : Cut (present s) (2^490 ||| 2^678) 0 := pairCut s h eq 678 490 339946579 (by decide +kernel)
include s h eq in
private theorem c686 : Cut (present s) (2^464 ||| 2^508) 0 := pairCut s h eq 464 508 75502610 (by decide +kernel)
include s h eq in
private theorem c687 : Cut (present s) (2^491 ||| 2^508) 0 := pairCut s h eq 491 508 8454273 (by decide +kernel)
include s h eq in
private theorem c688 : Cut (present s) (2^508 ||| 2^509) 0 := pairCut s h eq 509 508 8454273 (by decide +kernel)
include s h eq in
private theorem c689 : Cut (present s) (2^508 ||| 2^512) 0 := pairCut s h eq 512 508 142617685 (by decide +kernel)
include s h eq in
private theorem c690 : Cut (present s) (2^508 ||| 2^515) 0 := pairCut s h eq 515 508 8454273 (by decide +kernel)
include s h eq in
private theorem c691 : Cut (present s) (2^508 ||| 2^680) 0 := pairCut s h eq 680 508 75502674 (by decide +kernel)
include s h eq in
private theorem c692 : Cut (present s) (2^508 ||| 2^698) 0 := pairCut s h eq 698 508 340333769 (by decide +kernel)
include s h eq in
private theorem c693 : Cut (present s) (2^405 ||| 2^508) 0 := pairCut s h eq 405 508 8454273 (by decide +kernel)
include s h eq in
private theorem c694 : Cut (present s) (2^450 ||| 2^508) 0 := pairCut s h eq 450 508 75502610 (by decide +kernel)
include s h eq in
private theorem c695 : Cut (present s) (2^459 ||| 2^508) 0 := pairCut s h eq 459 508 8454273 (by decide +kernel)
include s h eq in
private theorem c696 : Cut (present s) (2^462 ||| 2^508) 0 := pairCut s h eq 462 508 142611474 (by decide +kernel)
include s h eq in
private theorem c697 : Cut (present s) (2^501 ||| 2^508) 0 := pairCut s h eq 501 508 8454273 (by decide +kernel)
include s h eq in
private theorem c698 : Cut (present s) (2^507 ||| 2^508) 0 := pairCut s h eq 507 508 8454273 (by decide +kernel)
include s h eq in
private theorem c699 : Cut (present s) (2^508 ||| 2^510) 0 := pairCut s h eq 510 508 142617685 (by decide +kernel)
include s h eq in
private theorem c700 : Cut (present s) (2^508 ||| 2^513) 0 := pairCut s h eq 513 508 8454273 (by decide +kernel)
include s h eq in
private theorem c701 : Cut (present s) (2^508 ||| 2^648) 0 := pairCut s h eq 648 508 340333769 (by decide +kernel)
include s h eq in
private theorem c702 : Cut (present s) (2^508 ||| 2^696) 0 := pairCut s h eq 696 508 340339789 (by decide +kernel)
include s h eq in
private theorem c703 : Cut (present s) (2^491 ||| 2^511) 0 := pairCut s h eq 491 511 75508821 (by decide +kernel)
include s h eq in
private theorem c704 : Cut (present s) (2^509 ||| 2^511) 0 := pairCut s h eq 509 511 75508821 (by decide +kernel)
include s h eq in
private theorem c705 : Cut (present s) (2^511 ||| 2^512) 0 := pairCut s h eq 512 511 279580842 (by decide +kernel)
include s h eq in
private theorem c706 : Cut (present s) (2^511 ||| 2^515) 0 := pairCut s h eq 515 511 279580842 (by decide +kernel)
include s h eq in
private theorem c707 : Cut (present s) (2^511 ||| 2^680) 0 := pairCut s h eq 680 511 75508757 (by decide +kernel)
include s h eq in
private theorem c708 : Cut (present s) (2^511 ||| 2^698) 0 := pairCut s h eq 698 511 75508757 (by decide +kernel)
include s h eq in
private theorem c709 : Cut (present s) (2^405 ||| 2^428 ||| 2^511) 0 := manyCut s h eq {405,428,511} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c710 : Cut (present s) (2^428 ||| 2^450 ||| 2^511) 0 := manyCut s h eq {428,450,511} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c711 : Cut (present s) (2^428 ||| 2^459 ||| 2^511) 0 := manyCut s h eq {428,459,511} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c712 : Cut (present s) (2^428 ||| 2^462 ||| 2^511) 0 := manyCut s h eq {428,462,511} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c713 : Cut (present s) (2^428 ||| 2^501 ||| 2^511) 0 := manyCut s h eq {428,501,511} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c714 : Cut (present s) (2^507 ||| 2^511) 0 := pairCut s h eq 507 511 201337941 (by decide +kernel)
include s h eq in
private theorem c715 : Cut (present s) (2^510 ||| 2^511) 0 := pairCut s h eq 510 511 279580842 (by decide +kernel)
include s h eq in
private theorem c716 : Cut (present s) (2^511 ||| 2^513) 0 := pairCut s h eq 513 511 279580842 (by decide +kernel)
include s h eq in
private theorem c717 : Cut (present s) (2^428 ||| 2^511 ||| 2^648) 0 := manyCut s h eq {428,511,648} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c718 : Cut (present s) (2^511 ||| 2^696) 0 := pairCut s h eq 696 511 350759957 (by decide +kernel)
include s h eq in
private theorem c719 : Cut (present s) (2^405 ||| 2^464 ||| 2^511) 0 := manyCut s h eq {405,464,511} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c720 : Cut (present s) (2^426 ||| 2^464 ||| 2^511) 0 := manyCut s h eq {426,464,511} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c721 : Cut (present s) (2^459 ||| 2^464 ||| 2^511) 0 := manyCut s h eq {459,464,511} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c722 : Cut (present s) (2^464 ||| 2^468 ||| 2^511) 0 := manyCut s h eq {464,468,511} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c723 : Cut (present s) (2^489 ||| 2^511) 0 := pairCut s h eq 489 511 201337941 (by decide +kernel)
include s h eq in
private theorem c724 : Cut (present s) (2^464 ||| 2^511 ||| 2^555) 0 := manyCut s h eq {464,511,555} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c725 : Cut (present s) (2^464 ||| 2^511 ||| 2^594) 0 := manyCut s h eq {464,511,594} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c726 : Cut (present s) (2^511 ||| 2^678) 0 := pairCut s h eq 678 511 350366741 (by decide +kernel)
include s h eq in
private theorem c727 : Cut (present s) (2^491 ||| 2^514) 0 := pairCut s h eq 491 514 8454273 (by decide +kernel)
include s h eq in
private theorem c728 : Cut (present s) (2^509 ||| 2^514) 0 := pairCut s h eq 509 514 8454273 (by decide +kernel)
include s h eq in
private theorem c729 : Cut (present s) (2^512 ||| 2^514) 0 := pairCut s h eq 512 514 279580842 (by decide +kernel)
include s h eq in
private theorem c730 : Cut (present s) (2^514 ||| 2^515) 0 := pairCut s h eq 515 514 271257643 (by decide +kernel)
include s h eq in
private theorem c731 : Cut (present s) (2^514 ||| 2^680) 0 := pairCut s h eq 680 514 339940547 (by decide +kernel)
include s h eq in
private theorem c732 : Cut (present s) (2^514 ||| 2^698) 0 := pairCut s h eq 698 514 340333769 (by decide +kernel)
include s h eq in
private theorem c733 : Cut (present s) (2^405 ||| 2^514) 0 := pairCut s h eq 405 514 8454273 (by decide +kernel)
include s h eq in
private theorem c734 : Cut (present s) (2^428 ||| 2^450 ||| 2^514) 0 := manyCut s h eq {428,450,514} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c735 : Cut (present s) (2^459 ||| 2^514) 0 := pairCut s h eq 459 514 8454273 (by decide +kernel)
include s h eq in
private theorem c736 : Cut (present s) (2^428 ||| 2^462 ||| 2^514) 0 := manyCut s h eq {428,462,514} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c737 : Cut (present s) (2^501 ||| 2^514) 0 := pairCut s h eq 501 514 8454273 (by decide +kernel)
include s h eq in
private theorem c738 : Cut (present s) (2^507 ||| 2^514) 0 := pairCut s h eq 507 514 8454273 (by decide +kernel)
include s h eq in
private theorem c739 : Cut (present s) (2^510 ||| 2^514) 0 := pairCut s h eq 510 514 279580842 (by decide +kernel)
include s h eq in
private theorem c740 : Cut (present s) (2^513 ||| 2^514) 0 := pairCut s h eq 513 514 271257643 (by decide +kernel)
include s h eq in
private theorem c741 : Cut (present s) (2^514 ||| 2^648) 0 := pairCut s h eq 648 514 340333769 (by decide +kernel)
include s h eq in
private theorem c742 : Cut (present s) (2^428 ||| 2^514 ||| 2^696) 0 := manyCut s h eq {428,514,696} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c743 : Cut (present s) (2^464 ||| 2^514 ||| 2^1581) 0 := manyCut s h eq {464,514,1581} {0,1,3} {0} 1 (by decide +kernel)
include s h eq in
private theorem c744 : Cut (present s) (2^426 ||| 2^464 ||| 2^514) 0 := manyCut s h eq {426,464,514} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c745 : Cut (present s) (2^464 ||| 2^468 ||| 2^514) 0 := manyCut s h eq {464,468,514} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c746 : Cut (present s) (2^489 ||| 2^514) 0 := pairCut s h eq 489 514 8454273 (by decide +kernel)
include s h eq in
private theorem c747 : Cut (present s) (2^514 ||| 2^555) 0 := pairCut s h eq 555 514 8454273 (by decide +kernel)
include s h eq in
private theorem c748 : Cut (present s) (2^514 ||| 2^594) 0 := pairCut s h eq 594 514 339940547 (by decide +kernel)
include s h eq in
private theorem c749 : Cut (present s) (2^464 ||| 2^514 ||| 2^678) 0 := manyCut s h eq {464,514,678} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c750 : Cut (present s) (2^428 ||| 2^679) 0 := pairCut s h eq 428 679 75502604 (by decide +kernel)
include s h eq in
private theorem c751 : Cut (present s) (2^491 ||| 2^679) 0 := pairCut s h eq 491 679 75503811 (by decide +kernel)
include s h eq in
private theorem c752 : Cut (present s) (2^509 ||| 2^679) 0 := pairCut s h eq 509 679 75503698 (by decide +kernel)
include s h eq in
private theorem c753 : Cut (present s) (2^512 ||| 2^679) 0 := pairCut s h eq 512 679 142617621 (by decide +kernel)
include s h eq in
private theorem c754 : Cut (present s) (2^515 ||| 2^679) 0 := pairCut s h eq 515 679 71309507 (by decide +kernel)
include s h eq in
private theorem c755 : Cut (present s) (2^679 ||| 2^680) 0 := pairCut s h eq 680 679 4325442 (by decide +kernel)
include s h eq in
private theorem c756 : Cut (present s) (2^679 ||| 2^698) 0 := pairCut s h eq 698 679 12583104 (by decide +kernel)
include s h eq in
private theorem c757 : Cut (present s) (2^405 ||| 2^679) 0 := pairCut s h eq 405 679 75503811 (by decide +kernel)
include s h eq in
private theorem c758 : Cut (present s) (2^417 ||| 2^679) 0 := pairCut s h eq 417 679 71309507 (by decide +kernel)
include s h eq in
private theorem c759 : Cut (present s) (2^426 ||| 2^679) 0 := pairCut s h eq 426 679 142611468 (by decide +kernel)
include s h eq in
private theorem c760 : Cut (present s) (2^429 ||| 2^679) 0 := pairCut s h eq 429 679 71308301 (by decide +kernel)
include s h eq in
private theorem c761 : Cut (present s) (2^679 ||| 2^1581) 0 := pairCut s h eq 1581 679 71308812 (by decide +kernel)
include s h eq in
private theorem c762 : Cut (present s) (2^679 ||| 2^1582) 0 := pairCut s h eq 1582 679 71308812 (by decide +kernel)
include s h eq in
private theorem c763 : Cut (present s) (2^679 ||| 2^1600) 0 := pairCut s h eq 1600 679 75503810 (by decide +kernel)
include s h eq in
private theorem c764 : Cut (present s) (2^679 ||| 2^832) 0 := pairCut s h eq 832 679 75503810 (by decide +kernel)
include s h eq in
private theorem c765 : Cut (present s) (2^468 ||| 2^679) 0 := pairCut s h eq 468 679 75502604 (by decide +kernel)
include s h eq in
private theorem c766 : Cut (present s) (2^489 ||| 2^679) 0 := pairCut s h eq 489 679 348330179 (by decide +kernel)
include s h eq in
private theorem c767 : Cut (present s) (2^510 ||| 2^679) 0 := pairCut s h eq 510 679 142617621 (by decide +kernel)
include s h eq in
private theorem c768 : Cut (present s) (2^513 ||| 2^679) 0 := pairCut s h eq 513 679 71309507 (by decide +kernel)
include s h eq in
private theorem c769 : Cut (present s) (2^594 ||| 2^679) 0 := pairCut s h eq 594 679 4325442 (by decide +kernel)
include s h eq in
private theorem c770 : Cut (present s) (2^678 ||| 2^679) 0 := pairCut s h eq 678 679 4325442 (by decide +kernel)
include s h eq in
private theorem c771 : Cut (present s) (2^459 ||| 2^1032) 0 := pairCut s h eq 1032 459 201332034 (by decide +kernel)
include s h eq in
private theorem c772 : Cut (present s) (2^555 ||| 2^849) 0 := pairCut s h eq 849 555 135271746 (by decide +kernel)
include s h eq in
private theorem c773 : Cut (present s) (2^555 ||| 2^939) 0 := pairCut s h eq 939 555 3145776 (by decide +kernel)
include s h eq in
private theorem c774 : Cut (present s) (2^555 ||| 2^1032) 0 := pairCut s h eq 1032 555 135271746 (by decide +kernel)
include s h eq in
private theorem c775 : Cut (present s) (2^555 ||| 2^1605) 0 := pairCut s h eq 1605 555 68165168 (by decide +kernel)
include s h eq in
private theorem c776 : Cut (present s) (2^555 ||| 2^1653) 0 := pairCut s h eq 1653 555 69213744 (by decide +kernel)
include s h eq in
private theorem c777 : Cut (present s) (2^555 ||| 2^1746) 0 := pairCut s h eq 1746 555 339219778 (by decide +kernel)
include s h eq in
private theorem c778 : Cut (present s) (2^555 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {555,1557,1558} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c779 : Cut (present s) (2^555 ||| 2^790 ||| 2^1557) 0 := manyCut s h eq {555,790,1557} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c780 : Cut (present s) (2^555 ||| 2^808) 0 := pairCut s h eq 808 555 336402992 (by decide +kernel)
include s h eq in
private theorem c781 : Cut (present s) (2^555 ||| 2^814) 0 := pairCut s h eq 814 555 470619398 (by decide +kernel)
include s h eq in
private theorem c782 : Cut (present s) (2^555 ||| 2^838) 0 := pairCut s h eq 838 555 338826502 (by decide +kernel)
include s h eq in
private theorem c783 : Cut (present s) (2^679 ||| 2^844) 0 := pairCut s h eq 844 679 482482370 (by decide +kernel)
include s h eq in
private theorem c784 : Cut (present s) (2^464 ||| 2^847) 0 := pairCut s h eq 847 464 67247122 (by decide +kernel)
include s h eq in
private theorem c785 : Cut (present s) (2^464 ||| 2^850) 0 := pairCut s h eq 850 464 67247122 (by decide +kernel)
include s h eq in
private theorem c786 : Cut (present s) (2^679 ||| 2^856) 0 := pairCut s h eq 856 679 75503810 (by decide +kernel)
include s h eq in
private theorem c787 : Cut (present s) (2^555 ||| 2^862) 0 := pairCut s h eq 862 555 339481862 (by decide +kernel)
include s h eq in
private theorem c788 : Cut (present s) (2^464 ||| 2^555 ||| 2^843 ||| 2^845) 0 := manyCut s h eq {464,555,843,845} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c789 : Cut (present s) (2^555 ||| 2^941) 0 := pairCut s h eq 941 555 3145776 (by decide +kernel)
include s h eq in
private theorem c790 : Cut (present s) (2^555 ||| 2^1034) 0 := pairCut s h eq 1034 555 135271746 (by decide +kernel)
include s h eq in
private theorem c791 : Cut (present s) (2^803 ||| 2^1606) 0 := pairCut s h eq 1606 803 407049776 (by decide +kernel)
include s h eq in
private theorem c792 : Cut (present s) (2^843 ||| 2^1557 ||| 2^1654) 0 := manyCut s h eq {843,1557,1654} {1,2,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c793 : Cut (present s) (2^802 ||| 2^843 ||| 2^893) 0 := manyCut s h eq {802,843,893} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c794 : Cut (present s) (2^464 ||| 2^1021) 0 := pairCut s h eq 1021 464 75502884 (by decide +kernel)
include s h eq in
private theorem c795 : Cut (present s) (2^464 ||| 2^697) 0 := pairCut s h eq 464 697 75502610 (by decide +kernel)
include s h eq in
private theorem c796 : Cut (present s) (2^491 ||| 2^697) 0 := pairCut s h eq 491 697 75503692 (by decide +kernel)
include s h eq in
private theorem c797 : Cut (present s) (2^512 ||| 2^697) 0 := pairCut s h eq 512 697 142617621 (by decide +kernel)
include s h eq in
private theorem c798 : Cut (present s) (2^697 ||| 2^1558) 0 := pairCut s h eq 1558 697 167778504 (by decide +kernel)
include s h eq in
private theorem c799 : Cut (present s) (2^697 ||| 2^1570) 0 := pairCut s h eq 1570 697 71310920 (by decide +kernel)
include s h eq in
private theorem c800 : Cut (present s) (2^697 ||| 2^1582) 0 := pairCut s h eq 1582 697 67640904 (by decide +kernel)
include s h eq in
private theorem c801 : Cut (present s) (2^697 ||| 2^1600) 0 := pairCut s h eq 1600 697 75503816 (by decide +kernel)
include s h eq in
private theorem c802 : Cut (present s) (2^697 ||| 2^1606) 0 := pairCut s h eq 1606 697 75503122 (by decide +kernel)
include s h eq in
private theorem c803 : Cut (present s) (2^697 ||| 2^1642) 0 := pairCut s h eq 1642 697 167778380 (by decide +kernel)
include s h eq in
private theorem c804 : Cut (present s) (2^697 ||| 2^1654) 0 := pairCut s h eq 1654 697 69212360 (by decide +kernel)
include s h eq in
private theorem c805 : Cut (present s) (2^697 ||| 2^1747) 0 := pairCut s h eq 1747 697 71310920 (by decide +kernel)
include s h eq in
private theorem c806 : Cut (present s) (2^1746) (2^831) := propagate (add 1035 (c106 s h eq) (add 915 (c79 s h eq) (add 807 (c62 s h eq) (add 936 (c85 s h eq) (add 1323 (c118 s h eq) (add 825 (c65 s h eq) (add 846 (c68 s h eq) (add 1233 (c116 s h eq) (add 852 (c70 s h eq) (add 1011 (c101 s h eq) (add 987 (c94 s h eq) (add 801 (c513 s h eq) (add 843 (c515 s h eq) (add 849 (c516 s h eq) (add 855 (c517 s h eq) (add 891 (c518 s h eq) (add 939 (c519 s h eq) (add 1032 (c520 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c807 : Cut (present s) (2^464 ||| 2^511) (2^678 ||| 2^594 ||| 2^555 ||| 2^513) := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 696 (c301 s h eq) (add 648 (c299 s h eq) (add 507 (c295 s h eq) (add 501 (c294 s h eq) (add 474 (c293 s h eq) (add 465 (c292 s h eq) (add 462 (c291 s h eq) (add 450 (c289 s h eq) (add 429 (c288 s h eq) (add 417 (c287 s h eq) (add 510 (c715 s h eq) (add 405 (c719 s h eq) (add 426 (c720 s h eq) (add 459 (c721 s h eq) (add 468 (c722 s h eq) (add 489 (c723 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c808 : Cut (present s) (2^464) (2^679 ||| 2^678 ||| 2^594 ||| 2^555 ||| 2^514 ||| 2^513 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 697 (c795 s h eq) (add 508 (c686 s h eq) (add 463 (c521 s h eq) (add 696 (c301 s h eq) (add 648 (c299 s h eq) (add 507 (c295 s h eq) (add 501 (c294 s h eq) (add 474 (c293 s h eq) (add 465 (c292 s h eq) (add 462 (c291 s h eq) (add 450 (c289 s h eq) (add 429 (c288 s h eq) (add 417 (c287 s h eq) (add 511 (c807 s h eq) (add 490 (c1 s h) (add 405 (c675 s h eq) (add 426 (c676 s h eq) (add 459 (c678 s h eq) (add 468 (c679 s h eq) (add 489 (c680 s h eq) (add 510 (c681 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c809 : Cut (present s) (2^464) (2^679 ||| 2^678 ||| 2^594 ||| 2^555 ||| 2^514 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 697 (c795 s h eq) (add 508 (c686 s h eq) (add 463 (c521 s h eq) (add 513 (c808 s h eq) (add 490 (c682 s h eq) (add 511 (c716 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c810 : Cut (present s) (2^464) (2^679 ||| 2^678 ||| 2^594 ||| 2^555 ||| 2^427) := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 696 (c301 s h eq) (add 648 (c299 s h eq) (add 507 (c295 s h eq) (add 501 (c294 s h eq) (add 474 (c293 s h eq) (add 465 (c292 s h eq) (add 462 (c291 s h eq) (add 450 (c289 s h eq) (add 429 (c288 s h eq) (add 417 (c287 s h eq) (add 514 (c809 s h eq) (add 405 (c733 s h eq) (add 459 (c735 s h eq) (add 510 (c739 s h eq) (add 513 (c740 s h eq) (add 426 (c744 s h eq) (add 468 (c745 s h eq) (add 489 (c746 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c811 : Cut (present s) (2^464) (2^679 ||| 2^594 ||| 2^555 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 697 (c795 s h eq) (add 508 (c686 s h eq) (add 463 (c521 s h eq) (add 678 (c810 s h eq) (add 490 (c685 s h eq) (add 511 (c726 s h eq) (add 514 (c749 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c812 : Cut (present s) (2^428 ||| 2^1829) (2^1570 ||| 2^1558) := propagate (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1594 (c125 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1747 (c455 s h eq) (add 1642 (c355 s h eq) (add 1582 (c560 s h eq) (add 1600 (c561 s h eq) (add 1606 (c562 s h eq) (add 1654 (c563 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c813 : Cut (present s) (2^464) (2^679 ||| 2^555 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 697 (c795 s h eq) (add 508 (c686 s h eq) (add 463 (c521 s h eq) (add 594 (c811 s h eq) (add 490 (c684 s h eq) (add 514 (c748 s h eq) (add 511 (c725 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c814 : Cut (present s) (2^464 ||| 2^1581) 0 := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 697 (c795 s h eq) (add 508 (c686 s h eq) (add 463 (c521 s h eq) (add 427 (c185 s h eq) (add 490 (c677 s h eq) (add 679 (c761 s h eq) (add 514 (c743 s h eq) (add 511 (c1 s h) (add 555 (c813 s h eq) (add 0 (c724 s h eq) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c815 : Cut (present s) (2^845 ||| 2^891 ||| 2^1829) (2^1021 ||| 2^862 ||| 2^856 ||| 2^844 ||| 2^838 ||| 2^832) := propagate (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1036 (c107 s h eq) (add 1039 (c109 s h eq) (add 1042 (c110 s h eq) (add 1045 (c111 s h eq) (add 919 (c81 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 2350 (c178 s h eq) (add 811 (c64 s h eq) (add 1327 (c119 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 1282 (c117 s h eq) (add 952 (c91 s h eq) (add 1081 (c112 s h eq) (add 1084 (c113 s h eq) (add 835 (c67 s h eq) (add 2374 (c179 s h eq) (add 970 (c92 s h eq) (add 976 (c93 s h eq) (add 1105 (c114 s h eq) (add 1108 (c115 s h eq) (add 853 (c71 s h eq) (add 859 (c73 s h eq) (add 988 (c95 s h eq) (add 991 (c97 s h eq) (add 994 (c98 s h eq) (add 997 (c99 s h eq) (add 1000 (c100 s h eq) (add 874 (c74 s h eq) (add 880 (c75 s h eq) (add 1012 (c102 s h eq) (add 1015 (c104 s h eq) (add 1018 (c105 s h eq) (add 895 (c76 s h eq) (add 1060 (c402 s h eq) (add 940 (c401 s h eq) (add 916 (c400 s h eq) (add 898 (c399 s h eq) (add 892 (c398 s h eq) (add 850 (c397 s h eq) (add 847 (c396 s h eq) (add 826 (c278 s h eq) (add 814 (c277 s h eq) (add 808 (c276 s h eq) (add 790 (c275 s h eq) (add 1033 (c440 s h eq) (add 802 (c646 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c816 : Cut (present s) (2^464 ||| 2^555 ||| 2^891 ||| 2^1829) 0 := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 559 (c36 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 1037 (c108 s h eq) (add 917 (c80 s h eq) (add 809 (c63 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c69 s h eq) (add 2387 (c180 s h eq) (add 854 (c72 s h eq) (add 2393 (c181 s h eq) (add 1013 (c103 s h eq) (add 989 (c96 s h eq) (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1036 (c107 s h eq) (add 1039 (c109 s h eq) (add 1042 (c110 s h eq) (add 1045 (c111 s h eq) (add 919 (c81 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 2350 (c178 s h eq) (add 811 (c64 s h eq) (add 1327 (c119 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 1282 (c117 s h eq) (add 952 (c91 s h eq) (add 1081 (c112 s h eq) (add 1084 (c113 s h eq) (add 835 (c67 s h eq) (add 2374 (c179 s h eq) (add 970 (c92 s h eq) (add 976 (c93 s h eq) (add 1105 (c114 s h eq) (add 1108 (c115 s h eq) (add 853 (c71 s h eq) (add 859 (c73 s h eq) (add 988 (c95 s h eq) (add 991 (c97 s h eq) (add 994 (c98 s h eq) (add 997 (c99 s h eq) (add 1000 (c100 s h eq) (add 874 (c74 s h eq) (add 880 (c75 s h eq) (add 1012 (c102 s h eq) (add 1015 (c104 s h eq) (add 1018 (c105 s h eq) (add 895 (c76 s h eq) (add 697 (c795 s h eq) (add 1021 (c794 s h eq) (add 508 (c686 s h eq) (add 463 (c521 s h eq) (add 833 (c283 s h eq) (add 857 (c437 s h eq) (add 851 (c436 s h eq) (add 941 (c419 s h eq) (add 893 (c416 s h eq) (add 1060 (c402 s h eq) (add 940 (c401 s h eq) (add 916 (c400 s h eq) (add 898 (c399 s h eq) (add 892 (c398 s h eq) (add 850 (c397 s h eq) (add 847 (c396 s h eq) (add 826 (c278 s h eq) (add 814 (c277 s h eq) (add 808 (c276 s h eq) (add 790 (c275 s h eq) (add 427 (c262 s h eq) (add 490 (c683 s h eq) (add 514 (c747 s h eq) (add 838 (c782 s h eq) (add 862 (c787 s h eq) (add 1034 (c790 s h eq) (add 511 (c724 s h eq) (add 679 (c1 s h) (add 832 (c764 s h eq) (add 844 (c783 s h eq) (add 856 (c786 s h eq) (add 845 (c815 s h eq) (add 803 (c5 s h) (add 802 (c632 s h eq) (add 1033 (c640 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c817 : Cut (present s) (2^679 ||| 2^891) (2^696 ||| 2^648 ||| 2^555 ||| 2^462 ||| 2^450 ||| 2^429) := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 513 (c657 s h eq) (add 507 (c656 s h eq) (add 501 (c651 s h eq) (add 474 (c649 s h eq) (add 465 (c630 s h eq) (add 459 (c439 s h eq) (add 417 (c438 s h eq) (add 405 (c757 s h eq) (add 426 (c759 s h eq) (add 468 (c765 s h eq) (add 489 (c766 s h eq) (add 510 (c767 s h eq) (add 594 (c769 s h eq) (add 678 (c770 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c818 : Cut (present s) (2^464 ||| 2^891 ||| 2^1829) 0 := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 513 (c657 s h eq) (add 507 (c656 s h eq) (add 501 (c651 s h eq) (add 474 (c649 s h eq) (add 465 (c630 s h eq) (add 459 (c439 s h eq) (add 417 (c438 s h eq) (add 429 (c288 s h eq) (add 450 (c289 s h eq) (add 462 (c291 s h eq) (add 648 (c299 s h eq) (add 696 (c301 s h eq) (add 555 (c816 s h eq) (add 679 (c817 s h eq) (add 427 (c813 s h eq) (add 426 (c200 s h eq) (add 468 (c248 s h eq) (add 489 (c250 s h eq) (add 405 (c286 s h eq) (add 510 (c296 s h eq) (add 594 (c298 s h eq) (add 678 (c300 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c819 : Cut (present s) (2^428 ||| 2^450) (2^697) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 679 (c750 s h eq) (add 490 (c668 s h eq) (add 427 (c182 s h eq) (add 463 (c537 s h eq) (add 508 (c694 s h eq) (add 511 (c710 s h eq) (add 514 (c734 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c820 : Cut (present s) (2^428 ||| 2^462) (2^697) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 679 (c750 s h eq) (add 490 (c668 s h eq) (add 427 (c182 s h eq) (add 463 (c538 s h eq) (add 508 (c696 s h eq) (add 511 (c712 s h eq) (add 514 (c736 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c821 : Cut (present s) (2^428 ||| 2^510) (2^697) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 679 (c750 s h eq) (add 490 (c668 s h eq) (add 427 (c182 s h eq) (add 508 (c699 s h eq) (add 511 (c715 s h eq) (add 514 (c739 s h eq) (add 463 (c613 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c822 : Cut (present s) (2^891 ||| 2^1829) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 1575 (c120 s h eq) (add 1578 (c122 s h eq) (add 1593 (c124 s h eq) (add 1602 (c126 s h eq) (add 1737 (c150 s h eq) (add 1743 (c153 s h eq) (add 1749 (c156 s h eq) (add 1647 (c132 s h eq) (add 1650 (c134 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 1641 (c499 s h eq) (add 698 (c274 s h eq) (add 680 (c273 s h eq) (add 515 (c272 s h eq) (add 512 (c271 s h eq) (add 509 (c270 s h eq) (add 491 (c269 s h eq) (add 1570 (c304 s h eq) (add 417 (c438 s h eq) (add 459 (c439 s h eq) (add 1569 (c461 s h eq) (add 1746 (c518 s h eq) (add 465 (c630 s h eq) (add 474 (c649 s h eq) (add 501 (c651 s h eq) (add 507 (c656 s h eq) (add 513 (c657 s h eq) (add 464 (c818 s h eq) (add 428 (c2 s h) (add 427 (c182 s h eq) (add 1599 (c584 s h eq) (add 1581 (c599 s h eq) (add 1605 (c600 s h eq) (add 1653 (c601 s h eq) (add 426 (c604 s h eq) (add 429 (c605 s h eq) (add 468 (c608 s h eq) (add 489 (c610 s h eq) (add 555 (c615 s h eq) (add 594 (c616 s h eq) (add 678 (c618 s h eq) (add 490 (c668 s h eq) (add 679 (c750 s h eq) (add 1558 (c812 s h eq) (add 1557 (c6 s h) (add 697 (c798 s h eq) (add 648 (c583 s h eq) (add 405 (c221 s h eq) (add 450 (c819 s h eq) (add 462 (c820 s h eq) (add 510 (c821 s h eq) (add 696 (c0 s h) (add 463 (c619 s h eq) (add 508 (c702 s h eq) (add 511 (c718 s h eq) (add 514 (c742 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c823 : Cut (present s) (2^428 ||| 2^697 ||| 2^1829) 0 := propagate (add 1558 (c798 s h eq) (add 1570 (c799 s h eq) (add 0 (c812 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c824 : Cut (present s) (2^428 ||| 2^463) (2^513 ||| 2^510 ||| 2^462 ||| 2^450) := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 678 (c618 s h eq) (add 594 (c616 s h eq) (add 555 (c615 s h eq) (add 489 (c610 s h eq) (add 474 (c609 s h eq) (add 468 (c608 s h eq) (add 465 (c607 s h eq) (add 429 (c605 s h eq) (add 426 (c604 s h eq) (add 417 (c603 s h eq) (add 405 (c602 s h eq) (add 459 (c606 s h eq) (add 501 (c611 s h eq) (add 507 (c612 s h eq) (add 648 (c617 s h eq) (add 696 (c619 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c825 : Cut (present s) (2^508) 1254114127528279663858649767595000502641142638883273891077136701931016004125539617828996636955076525953806523755444041290186905347987649256801844609512244493827556599524620392393370426476790729813547548672 := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 405 (c693 s h eq) (add 459 (c695 s h eq) (add 501 (c697 s h eq) (add 507 (c698 s h eq) (add 648 (c701 s h eq) (add 696 (c702 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c826 : Cut (present s) (2^428 ||| 2^511) (2^513 ||| 2^510 ||| 2^462 ||| 2^450) := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 678 (c618 s h eq) (add 594 (c616 s h eq) (add 555 (c615 s h eq) (add 489 (c610 s h eq) (add 474 (c609 s h eq) (add 468 (c608 s h eq) (add 465 (c607 s h eq) (add 429 (c605 s h eq) (add 426 (c604 s h eq) (add 417 (c603 s h eq) (add 405 (c709 s h eq) (add 459 (c711 s h eq) (add 501 (c713 s h eq) (add 507 (c714 s h eq) (add 648 (c717 s h eq) (add 696 (c718 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c827 : Cut (present s) (2^428) (2^697 ||| 2^513) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 510 (c821 s h eq) (add 462 (c820 s h eq) (add 450 (c819 s h eq) (add 679 (c750 s h eq) (add 490 (c668 s h eq) (add 678 (c618 s h eq) (add 594 (c616 s h eq) (add 555 (c615 s h eq) (add 489 (c610 s h eq) (add 474 (c609 s h eq) (add 468 (c608 s h eq) (add 465 (c607 s h eq) (add 429 (c605 s h eq) (add 426 (c604 s h eq) (add 417 (c603 s h eq) (add 427 (c182 s h eq) (add 463 (c824 s h eq) (add 508 (c825 s h eq) (add 511 (c826 s h eq) (add 514 (c1 s h) (add 405 (c733 s h eq) (add 459 (c735 s h eq) (add 501 (c737 s h eq) (add 507 (c738 s h eq) (add 648 (c741 s h eq) (add 696 (c742 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c828 : Cut (present s) (2^428 ||| 2^1829) 0 := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 427 (c182 s h eq) (add 490 (c668 s h eq) (add 679 (c750 s h eq) (add 697 (c823 s h eq) (add 513 (c827 s h eq) (add 463 (c614 s h eq) (add 508 (c700 s h eq) (add 511 (c716 s h eq) (add 514 (c740 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c829 : Cut (present s) (2^464) (2^679 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 697 (c795 s h eq) (add 508 (c686 s h eq) (add 463 (c521 s h eq) (add 555 (c813 s h eq) (add 490 (c683 s h eq) (add 514 (c747 s h eq) (add 511 (c724 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c830 : Cut (present s) (2^427 ||| 2^464) 0 := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 696 (c301 s h eq) (add 648 (c299 s h eq) (add 507 (c295 s h eq) (add 501 (c294 s h eq) (add 474 (c293 s h eq) (add 465 (c292 s h eq) (add 462 (c291 s h eq) (add 450 (c289 s h eq) (add 429 (c288 s h eq) (add 417 (c287 s h eq) (add 426 (c200 s h eq) (add 468 (c248 s h eq) (add 489 (c250 s h eq) (add 555 (c262 s h eq) (add 405 (c286 s h eq) (add 510 (c296 s h eq) (add 594 (c298 s h eq) (add 678 (c300 s h eq) (add 459 (c290 s h eq) (add 513 (c297 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c831 : Cut (present s) (2^459 ||| 2^1829) 0 := propagate (add 500 (c16 s h eq) (add 608 (c45 s h eq) (add 2051 (c176 s h eq) (add 704 (c57 s h eq) (add 560 (c37 s h eq) (add 554 (c34 s h eq) (add 419 (c10 s h eq) (add 536 (c28 s h eq) (add 524 (c23 s h eq) (add 2060 (c177 s h eq) (add 518 (c19 s h eq) (add 1035 (c106 s h eq) (add 915 (c79 s h eq) (add 807 (c62 s h eq) (add 936 (c85 s h eq) (add 1323 (c118 s h eq) (add 825 (c65 s h eq) (add 846 (c68 s h eq) (add 1233 (c116 s h eq) (add 852 (c70 s h eq) (add 1011 (c101 s h eq) (add 987 (c94 s h eq) (add 1037 (c108 s h eq) (add 917 (c80 s h eq) (add 809 (c63 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c69 s h eq) (add 2387 (c180 s h eq) (add 854 (c72 s h eq) (add 2393 (c181 s h eq) (add 1013 (c103 s h eq) (add 989 (c96 s h eq) (add 512 (c271 s h eq) (add 515 (c272 s h eq) (add 680 (c273 s h eq) (add 698 (c274 s h eq) (add 491 (c269 s h eq) (add 509 (c270 s h eq) (add 428 (c828 s h eq) (add 464 (c2 s h) (add 941 (c417 s h eq) (add 857 (c285 s h eq) (add 851 (c284 s h eq) (add 833 (c283 s h eq) (add 939 (c281 s h eq) (add 855 (c280 s h eq) (add 849 (c279 s h eq) (add 831 (c237 s h eq) (add 891 (c822 s h eq) (add 1034 (c337 s h eq) (add 893 (c413 s h eq) (add 801 (c557 s h eq) (add 803 (c644 s h eq) (add 1032 (c771 s h eq) (add 843 (c3 s h) (add 845 (c5 s h) (add 0 (c322 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c832 : Cut (present s) (2^1829) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 630 (c49 s h eq) (add 1575 (c120 s h eq) (add 1578 (c122 s h eq) (add 1965 (c174 s h eq) (add 1593 (c124 s h eq) (add 1602 (c126 s h eq) (add 1737 (c150 s h eq) (add 1743 (c153 s h eq) (add 1749 (c156 s h eq) (add 2037 (c175 s h eq) (add 1647 (c132 s h eq) (add 1650 (c134 s h eq) (add 1035 (c106 s h eq) (add 915 (c79 s h eq) (add 807 (c62 s h eq) (add 936 (c85 s h eq) (add 1323 (c118 s h eq) (add 825 (c65 s h eq) (add 846 (c68 s h eq) (add 1233 (c116 s h eq) (add 852 (c70 s h eq) (add 1011 (c101 s h eq) (add 987 (c94 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 1594 (c125 s h eq) (add 1603 (c127 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1037 (c108 s h eq) (add 917 (c80 s h eq) (add 809 (c63 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c69 s h eq) (add 2387 (c180 s h eq) (add 854 (c72 s h eq) (add 2393 (c181 s h eq) (add 1013 (c103 s h eq) (add 989 (c96 s h eq) (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1036 (c107 s h eq) (add 1039 (c109 s h eq) (add 1042 (c110 s h eq) (add 1045 (c111 s h eq) (add 919 (c81 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 2350 (c178 s h eq) (add 811 (c64 s h eq) (add 1327 (c119 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 1282 (c117 s h eq) (add 952 (c91 s h eq) (add 1081 (c112 s h eq) (add 1084 (c113 s h eq) (add 835 (c67 s h eq) (add 2374 (c179 s h eq) (add 970 (c92 s h eq) (add 976 (c93 s h eq) (add 1105 (c114 s h eq) (add 1108 (c115 s h eq) (add 853 (c71 s h eq) (add 859 (c73 s h eq) (add 988 (c95 s h eq) (add 991 (c97 s h eq) (add 994 (c98 s h eq) (add 997 (c99 s h eq) (add 1000 (c100 s h eq) (add 874 (c74 s h eq) (add 880 (c75 s h eq) (add 1012 (c102 s h eq) (add 1015 (c104 s h eq) (add 1018 (c105 s h eq) (add 895 (c76 s h eq) (add 491 (c269 s h eq) (add 509 (c270 s h eq) (add 512 (c271 s h eq) (add 515 (c272 s h eq) (add 680 (c273 s h eq) (add 698 (c274 s h eq) (add 790 (c275 s h eq) (add 808 (c276 s h eq) (add 814 (c277 s h eq) (add 826 (c278 s h eq) (add 1642 (c355 s h eq) (add 1747 (c455 s h eq) (add 1641 (c499 s h eq) (add 891 (c822 s h eq) (add 428 (c828 s h eq) (add 464 (c2 s h) (add 831 (c237 s h eq) (add 849 (c279 s h eq) (add 855 (c280 s h eq) (add 939 (c281 s h eq) (add 833 (c283 s h eq) (add 851 (c284 s h eq) (add 857 (c285 s h eq) (add 417 (c287 s h eq) (add 429 (c288 s h eq) (add 450 (c289 s h eq) (add 462 (c291 s h eq) (add 465 (c292 s h eq) (add 474 (c293 s h eq) (add 501 (c294 s h eq) (add 507 (c295 s h eq) (add 648 (c299 s h eq) (add 696 (c301 s h eq) (add 941 (c417 s h eq) (add 847 (c784 s h eq) (add 850 (c785 s h eq) (add 1021 (c794 s h eq) (add 1581 (c814 s h eq) (add 1746 (c806 s h eq) (add 427 (c830 s h eq) (add 679 (c829 s h eq) (add 405 (c757 s h eq) (add 426 (c759 s h eq) (add 1582 (c762 s h eq) (add 1600 (c763 s h eq) (add 832 (c764 s h eq) (add 468 (c765 s h eq) (add 489 (c766 s h eq) (add 510 (c767 s h eq) (add 513 (c768 s h eq) (add 594 (c769 s h eq) (add 678 (c770 s h eq) (add 844 (c783 s h eq) (add 856 (c786 s h eq) (add 459 (c831 s h eq) (add 555 (c0 s h) (add 1570 (c327 s h eq) (add 1569 (c479 s h eq) (add 801 (c582 s h eq) (add 1599 (c590 s h eq) (add 1032 (c774 s h eq) (add 1605 (c775 s h eq) (add 1653 (c776 s h eq) (add 838 (c782 s h eq) (add 862 (c787 s h eq) (add 1034 (c790 s h eq) (add 1557 (c6 s h) (add 843 (c3 s h) (add 1558 (c778 s h eq) (add 1654 (c792 s h eq) (add 845 (c788 s h eq) (add 1606 (c7 s h) (add 1060 (c559 s h eq) (add 803 (c791 s h eq) (add 893 (c5 s h) (add 892 (c408 s h eq) (add 898 (c409 s h eq) (add 916 (c410 s h eq) (add 940 (c411 s h eq) (add 1033 (c435 s h eq) (add 802 (c793 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c833 : Cut (present s) (2^555 ||| 2^679 ||| 2^843 ||| 2^893) 0 := propagate (add 1575 (c120 s h eq) (add 1578 (c122 s h eq) (add 1965 (c174 s h eq) (add 1593 (c124 s h eq) (add 1602 (c126 s h eq) (add 1737 (c150 s h eq) (add 1743 (c153 s h eq) (add 1749 (c156 s h eq) (add 2037 (c175 s h eq) (add 1647 (c132 s h eq) (add 1650 (c134 s h eq) (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1036 (c107 s h eq) (add 1039 (c109 s h eq) (add 1042 (c110 s h eq) (add 1045 (c111 s h eq) (add 919 (c81 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 2350 (c178 s h eq) (add 811 (c64 s h eq) (add 1327 (c119 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 1282 (c117 s h eq) (add 952 (c91 s h eq) (add 1081 (c112 s h eq) (add 1084 (c113 s h eq) (add 835 (c67 s h eq) (add 2374 (c179 s h eq) (add 970 (c92 s h eq) (add 976 (c93 s h eq) (add 1105 (c114 s h eq) (add 1108 (c115 s h eq) (add 853 (c71 s h eq) (add 859 (c73 s h eq) (add 988 (c95 s h eq) (add 991 (c97 s h eq) (add 994 (c98 s h eq) (add 997 (c99 s h eq) (add 1000 (c100 s h eq) (add 874 (c74 s h eq) (add 880 (c75 s h eq) (add 1012 (c102 s h eq) (add 1015 (c104 s h eq) (add 1018 (c105 s h eq) (add 895 (c76 s h eq) (add 802 (c793 s h eq) (add 1033 (c435 s h eq) (add 844 (c414 s h eq) (add 1021 (c321 s h eq) (add 1060 (c412 s h eq) (add 940 (c411 s h eq) (add 916 (c410 s h eq) (add 898 (c409 s h eq) (add 892 (c408 s h eq) (add 850 (c407 s h eq) (add 847 (c406 s h eq) (add 826 (c405 s h eq) (add 862 (c787 s h eq) (add 838 (c782 s h eq) (add 814 (c781 s h eq) (add 808 (c780 s h eq) (add 1746 (c777 s h eq) (add 1653 (c776 s h eq) (add 1605 (c775 s h eq) (add 1599 (c590 s h eq) (add 1641 (c500 s h eq) (add 1569 (c479 s h eq) (add 1581 (c761 s h eq) (add 832 (c764 s h eq) (add 856 (c786 s h eq) (add 1557 (c6 s h) (add 790 (c4 s h) (add 0 (c779 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c834 : Cut (present s) (2^555) (2^680 ||| 2^679) := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 514 (c747 s h eq) (add 490 (c683 s h eq) (add 428 (c615 s h eq) (add 491 (c575 s h eq) (add 698 (c426 s h eq) (add 515 (c388 s h eq) (add 509 (c371 s h eq) (add 427 (c262 s h eq) (add 464 (c829 s h eq) (add 512 (c2 s h) (add 463 (c622 s h eq) (add 508 (c689 s h eq) (add 511 (c705 s h eq) (add 697 (c797 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c835 : Cut (present s) (2^555 ||| 2^893) (2^891) := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 1035 (c106 s h eq) (add 915 (c79 s h eq) (add 807 (c62 s h eq) (add 936 (c85 s h eq) (add 1323 (c118 s h eq) (add 825 (c65 s h eq) (add 846 (c68 s h eq) (add 1233 (c116 s h eq) (add 852 (c70 s h eq) (add 1011 (c101 s h eq) (add 987 (c94 s h eq) (add 1032 (c774 s h eq) (add 939 (c773 s h eq) (add 849 (c772 s h eq) (add 428 (c615 s h eq) (add 801 (c582 s h eq) (add 491 (c575 s h eq) (add 698 (c426 s h eq) (add 515 (c388 s h eq) (add 509 (c371 s h eq) (add 680 (c404 s h eq) (add 855 (c415 s h eq) (add 679 (c834 s h eq) (add 512 (c753 s h eq) (add 843 (c833 s h eq) (add 464 (c2 s h) (add 831 (c3 s h) (add 0 (c237 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c836 : Cut (present s) (2^464 ||| 2^555) (2^891 ||| 2^843) := propagate (add 1035 (c106 s h eq) (add 915 (c79 s h eq) (add 807 (c62 s h eq) (add 936 (c85 s h eq) (add 1323 (c118 s h eq) (add 825 (c65 s h eq) (add 846 (c68 s h eq) (add 1233 (c116 s h eq) (add 852 (c70 s h eq) (add 1011 (c101 s h eq) (add 987 (c94 s h eq) (add 1032 (c774 s h eq) (add 939 (c773 s h eq) (add 849 (c772 s h eq) (add 801 (c582 s h eq) (add 831 (c237 s h eq) (add 855 (c280 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c837 : Cut (present s) (2^555) (2^680 ||| 2^464) := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 428 (c615 s h eq) (add 491 (c575 s h eq) (add 698 (c426 s h eq) (add 515 (c388 s h eq) (add 509 (c371 s h eq) (add 679 (c834 s h eq) (add 512 (c2 s h) (add 0 (c753 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c838 : Cut (present s) (2^555) (2^891 ||| 2^843) := propagate (add 1035 (c106 s h eq) (add 915 (c79 s h eq) (add 807 (c62 s h eq) (add 936 (c85 s h eq) (add 1323 (c118 s h eq) (add 825 (c65 s h eq) (add 846 (c68 s h eq) (add 1233 (c116 s h eq) (add 852 (c70 s h eq) (add 1011 (c101 s h eq) (add 987 (c94 s h eq) (add 1032 (c774 s h eq) (add 939 (c773 s h eq) (add 849 (c772 s h eq) (add 801 (c582 s h eq) (add 464 (c836 s h eq) (add 680 (c837 s h eq) (add 831 (c238 s h eq) (add 855 (c392 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c839 : Cut (present s) (2^555) (2^891) := propagate (add 1575 (c120 s h eq) (add 1578 (c122 s h eq) (add 1965 (c174 s h eq) (add 1593 (c124 s h eq) (add 1602 (c126 s h eq) (add 1737 (c150 s h eq) (add 1743 (c153 s h eq) (add 1749 (c156 s h eq) (add 2037 (c175 s h eq) (add 1647 (c132 s h eq) (add 1650 (c134 s h eq) (add 1037 (c108 s h eq) (add 917 (c80 s h eq) (add 809 (c63 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c69 s h eq) (add 2387 (c180 s h eq) (add 854 (c72 s h eq) (add 2393 (c181 s h eq) (add 1013 (c103 s h eq) (add 989 (c96 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1594 (c125 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1034 (c790 s h eq) (add 941 (c789 s h eq) (add 1746 (c777 s h eq) (add 1653 (c776 s h eq) (add 1605 (c775 s h eq) (add 1599 (c590 s h eq) (add 1641 (c500 s h eq) (add 1569 (c479 s h eq) (add 1747 (c458 s h eq) (add 1570 (c327 s h eq) (add 893 (c835 s h eq) (add 843 (c838 s h eq) (add 680 (c320 s h eq) (add 851 (c430 s h eq) (add 679 (c834 s h eq) (add 464 (c837 s h eq) (add 1581 (c761 s h eq) (add 1582 (c762 s h eq) (add 1600 (c763 s h eq) (add 833 (c283 s h eq) (add 857 (c285 s h eq) (add 845 (c788 s h eq) (add 1557 (c6 s h) (add 803 (c5 s h) (add 1558 (c778 s h eq) (add 1654 (c792 s h eq) (add 1642 (c343 s h eq) (add 1606 (c791 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c840 : Cut (present s) (2^555 ||| 2^803) 0 := propagate (add 1650 (c134 s h eq) (add 1647 (c132 s h eq) (add 2037 (c175 s h eq) (add 1749 (c156 s h eq) (add 1743 (c153 s h eq) (add 1737 (c150 s h eq) (add 1602 (c126 s h eq) (add 1593 (c124 s h eq) (add 1965 (c174 s h eq) (add 1578 (c122 s h eq) (add 1575 (c120 s h eq) (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1036 (c107 s h eq) (add 1039 (c109 s h eq) (add 1042 (c110 s h eq) (add 1045 (c111 s h eq) (add 919 (c81 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 2350 (c178 s h eq) (add 811 (c64 s h eq) (add 1327 (c119 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 1282 (c117 s h eq) (add 952 (c91 s h eq) (add 1081 (c112 s h eq) (add 1084 (c113 s h eq) (add 835 (c67 s h eq) (add 2374 (c179 s h eq) (add 970 (c92 s h eq) (add 976 (c93 s h eq) (add 1105 (c114 s h eq) (add 1108 (c115 s h eq) (add 853 (c71 s h eq) (add 859 (c73 s h eq) (add 988 (c95 s h eq) (add 991 (c97 s h eq) (add 994 (c98 s h eq) (add 997 (c99 s h eq) (add 1000 (c100 s h eq) (add 874 (c74 s h eq) (add 880 (c75 s h eq) (add 1012 (c102 s h eq) (add 1015 (c104 s h eq) (add 1018 (c105 s h eq) (add 895 (c76 s h eq) (add 1569 (c479 s h eq) (add 1605 (c775 s h eq) (add 1653 (c776 s h eq) (add 1746 (c777 s h eq) (add 1599 (c590 s h eq) (add 1641 (c500 s h eq) (add 891 (c839 s h eq) (add 680 (c394 s h eq) (add 679 (c834 s h eq) (add 1581 (c761 s h eq) (add 1557 (c6 s h) (add 790 (c779 s h eq) (add 464 (c837 s h eq) (add 1021 (c794 s h eq) (add 856 (c786 s h eq) (add 844 (c783 s h eq) (add 832 (c764 s h eq) (add 1060 (c402 s h eq) (add 940 (c401 s h eq) (add 916 (c400 s h eq) (add 898 (c399 s h eq) (add 892 (c398 s h eq) (add 850 (c397 s h eq) (add 847 (c396 s h eq) (add 826 (c395 s h eq) (add 862 (c787 s h eq) (add 838 (c782 s h eq) (add 814 (c781 s h eq) (add 808 (c780 s h eq) (add 802 (c632 s h eq) (add 1033 (c640 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c841 : Cut (present s) (2^555) 0 := propagate (add 1575 (c120 s h eq) (add 1578 (c122 s h eq) (add 1965 (c174 s h eq) (add 1593 (c124 s h eq) (add 1602 (c126 s h eq) (add 1737 (c150 s h eq) (add 1743 (c153 s h eq) (add 1749 (c156 s h eq) (add 2037 (c175 s h eq) (add 1647 (c132 s h eq) (add 1650 (c134 s h eq) (add 1037 (c108 s h eq) (add 917 (c80 s h eq) (add 809 (c63 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c69 s h eq) (add 2387 (c180 s h eq) (add 854 (c72 s h eq) (add 2393 (c181 s h eq) (add 1013 (c103 s h eq) (add 989 (c96 s h eq) (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1036 (c107 s h eq) (add 1039 (c109 s h eq) (add 1042 (c110 s h eq) (add 1045 (c111 s h eq) (add 919 (c81 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 937 (c86 s h eq) (add 2350 (c178 s h eq) (add 811 (c64 s h eq) (add 1327 (c119 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 1282 (c117 s h eq) (add 952 (c91 s h eq) (add 1081 (c112 s h eq) (add 1084 (c113 s h eq) (add 835 (c67 s h eq) (add 2374 (c179 s h eq) (add 970 (c92 s h eq) (add 976 (c93 s h eq) (add 1105 (c114 s h eq) (add 1108 (c115 s h eq) (add 853 (c71 s h eq) (add 859 (c73 s h eq) (add 988 (c95 s h eq) (add 991 (c97 s h eq) (add 994 (c98 s h eq) (add 997 (c99 s h eq) (add 1000 (c100 s h eq) (add 874 (c74 s h eq) (add 880 (c75 s h eq) (add 1012 (c102 s h eq) (add 1015 (c104 s h eq) (add 1018 (c105 s h eq) (add 895 (c76 s h eq) (add 1569 (c479 s h eq) (add 1641 (c500 s h eq) (add 1599 (c590 s h eq) (add 1605 (c775 s h eq) (add 1653 (c776 s h eq) (add 1746 (c777 s h eq) (add 808 (c780 s h eq) (add 814 (c781 s h eq) (add 838 (c782 s h eq) (add 862 (c787 s h eq) (add 941 (c789 s h eq) (add 1034 (c790 s h eq) (add 891 (c839 s h eq) (add 680 (c394 s h eq) (add 826 (c395 s h eq) (add 847 (c396 s h eq) (add 850 (c397 s h eq) (add 892 (c398 s h eq) (add 898 (c399 s h eq) (add 916 (c400 s h eq) (add 940 (c401 s h eq) (add 1060 (c402 s h eq) (add 893 (c416 s h eq) (add 851 (c436 s h eq) (add 857 (c437 s h eq) (add 679 (c834 s h eq) (add 464 (c837 s h eq) (add 1581 (c761 s h eq) (add 832 (c764 s h eq) (add 844 (c783 s h eq) (add 856 (c786 s h eq) (add 833 (c283 s h eq) (add 1021 (c794 s h eq) (add 1557 (c6 s h) (add 790 (c779 s h eq) (add 803 (c840 s h eq) (add 845 (c5 s h) (add 1033 (c440 s h eq) (add 802 (c646 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c842 : Cut (present s) (2^679) (2^680 ||| 2^509 ||| 2^464 ||| 2^428) := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 491 (c751 s h eq) (add 512 (c753 s h eq) (add 515 (c754 s h eq) (add 698 (c756 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c843 : Cut (present s) (2^450 ||| 2^491) (2^697 ||| 2^679 ||| 2^514 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 508 (c694 s h eq) (add 463 (c537 s h eq) (add 490 (c669 s h eq) (add 511 (c703 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c844 : Cut (present s) (2^491) (2^697 ||| 2^679 ||| 2^508 ||| 2^463 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 490 (c669 s h eq) (add 511 (c703 s h eq) (add 514 (c727 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c845 : Cut (present s) (2^427 ||| 2^462 ||| 2^832) (2^428) := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 464 (c830 s h eq) (add 491 (c183 s h eq) (add 698 (c546 s h eq) (add 680 (c545 s h eq) (add 509 (c363 s h eq) (add 512 (c325 s h eq) (add 515 (c381 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c846 : Cut (present s) (2^427 ||| 2^510 ||| 2^832) (2^428) := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 464 (c830 s h eq) (add 491 (c183 s h eq) (add 698 (c546 s h eq) (add 680 (c545 s h eq) (add 512 (c260 s h eq) (add 509 (c369 s h eq) (add 515 (c386 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c847 : Cut (present s) (2^832 ||| 2^891) (2^1654 ||| 2^1631 ||| 2^1619 ||| 2^1599 ||| 2^1595 ||| 2^1577 ||| 2^941 ||| 2^857 ||| 2^851 ||| 2^845 ||| 2^833) := propagate (add 1037 (c108 s h eq) (add 917 (c80 s h eq) (add 809 (c63 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c69 s h eq) (add 854 (c72 s h eq) (add 1013 (c103 s h eq) (add 989 (c96 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1594 (c125 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1575 (c120 s h eq) (add 1578 (c122 s h eq) (add 1965 (c174 s h eq) (add 1593 (c124 s h eq) (add 1602 (c126 s h eq) (add 1737 (c150 s h eq) (add 1743 (c153 s h eq) (add 1749 (c156 s h eq) (add 2037 (c175 s h eq) (add 1647 (c132 s h eq) (add 1650 (c134 s h eq) (add 1664 (c138 s h eq) (add 1796 (c169 s h eq) (add 1670 (c139 s h eq) (add 1673 (c140 s h eq) (add 2060 (c177 s h eq) (add 1676 (c141 s h eq) (add 1679 (c142 s h eq) (add 1685 (c143 s h eq) (add 1688 (c144 s h eq) (add 1691 (c145 s h eq) (add 1694 (c146 s h eq) (add 1697 (c147 s h eq) (add 1700 (c148 s h eq) (add 1829 (c832 s h eq) (add 1703 (c149 s h eq) (add 1832 (c170 s h eq) (add 1835 (c171 s h eq) (add 1838 (c172 s h eq) (add 1841 (c173 s h eq) (add 1604 (c128 s h eq) (add 1739 (c152 s h eq) (add 2387 (c180 s h eq) (add 1616 (c129 s h eq) (add 1745 (c155 s h eq) (add 2051 (c176 s h eq) (add 1622 (c130 s h eq) (add 1751 (c158 s h eq) (add 2393 (c181 s h eq) (add 1628 (c131 s h eq) (add 1757 (c159 s h eq) (add 1760 (c160 s h eq) (add 1763 (c161 s h eq) (add 1766 (c162 s h eq) (add 1769 (c163 s h eq) (add 1772 (c164 s h eq) (add 1775 (c165 s h eq) (add 1652 (c136 s h eq) (add 1781 (c166 s h eq) (add 1787 (c168 s h eq) (add 1784 (c167 s h eq) (add 1661 (c137 s h eq) (add 1746 (c597 s h eq) (add 1748 (c556 s h eq) (add 1667 (c555 s h eq) (add 1606 (c549 s h eq) (add 1600 (c548 s h eq) (add 1582 (c547 s h eq) (add 1625 (c429 s h eq) (add 1034 (c336 s h eq) (add 1601 (c319 s h eq) (add 1613 (c225 s h eq) (add 1570 (c304 s h eq) (add 893 (c416 s h eq) (add 1747 (c441 s h eq) (add 1569 (c461 s h eq) (add 1571 (c629 s h eq) (add 803 (c5 s h) (add 1642 (c343 s h eq) (add 1641 (c485 s h eq) (add 1605 (c641 s h eq) (add 1653 (c642 s h eq) (add 1655 (c643 s h eq) (add 1558 (c7 s h) (add 1583 (c208 s h eq) (add 1790 (c220 s h eq) (add 1581 (c598 s h eq) (add 1557 (c6 s h) (add 1607 (c211 s h eq) (add 1649 (c216 s h eq) (add 1580 (c550 s h eq) (add 1643 (c215 s h eq) (add 1559 (c206 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c848 : Cut (present s) (2^463 ||| 2^512 ||| 2^832 ||| 2^1558) (2^891 ||| 2^843) := propagate (add 1035 (c106 s h eq) (add 915 (c79 s h eq) (add 807 (c62 s h eq) (add 936 (c85 s h eq) (add 1323 (c118 s h eq) (add 825 (c65 s h eq) (add 846 (c68 s h eq) (add 1233 (c116 s h eq) (add 852 (c70 s h eq) (add 1011 (c101 s h eq) (add 987 (c94 s h eq) (add 1575 (c120 s h eq) (add 1578 (c122 s h eq) (add 1965 (c174 s h eq) (add 1593 (c124 s h eq) (add 1602 (c126 s h eq) (add 1737 (c150 s h eq) (add 1743 (c153 s h eq) (add 1749 (c156 s h eq) (add 2037 (c175 s h eq) (add 1647 (c132 s h eq) (add 1650 (c134 s h eq) (add 1664 (c138 s h eq) (add 1796 (c169 s h eq) (add 1670 (c139 s h eq) (add 1673 (c140 s h eq) (add 2060 (c177 s h eq) (add 1676 (c141 s h eq) (add 1679 (c142 s h eq) (add 1685 (c143 s h eq) (add 1688 (c144 s h eq) (add 1691 (c145 s h eq) (add 1694 (c146 s h eq) (add 1697 (c147 s h eq) (add 1700 (c148 s h eq) (add 1829 (c832 s h eq) (add 1703 (c149 s h eq) (add 1832 (c170 s h eq) (add 1835 (c171 s h eq) (add 1838 (c172 s h eq) (add 1841 (c173 s h eq) (add 1604 (c128 s h eq) (add 1739 (c152 s h eq) (add 2387 (c180 s h eq) (add 1616 (c129 s h eq) (add 1745 (c155 s h eq) (add 2051 (c176 s h eq) (add 1622 (c130 s h eq) (add 1751 (c158 s h eq) (add 2393 (c181 s h eq) (add 1628 (c131 s h eq) (add 1757 (c159 s h eq) (add 1760 (c160 s h eq) (add 1763 (c161 s h eq) (add 1766 (c162 s h eq) (add 1769 (c163 s h eq) (add 1772 (c164 s h eq) (add 1775 (c165 s h eq) (add 1652 (c136 s h eq) (add 1781 (c166 s h eq) (add 1787 (c168 s h eq) (add 1784 (c167 s h eq) (add 1661 (c137 s h eq) (add 1631 (c553 s h eq) (add 1619 (c552 s h eq) (add 1595 (c551 s h eq) (add 1577 (c534 s h eq) (add 939 (c527 s h eq) (add 849 (c525 s h eq) (add 1599 (c589 s h eq) (add 1746 (c597 s h eq) (add 1748 (c556 s h eq) (add 1667 (c555 s h eq) (add 1625 (c429 s h eq) (add 855 (c393 s h eq) (add 1601 (c319 s h eq) (add 831 (c240 s h eq) (add 1583 (c208 s h eq) (add 1790 (c220 s h eq) (add 1032 (c282 s h eq) (add 1581 (c598 s h eq) (add 801 (c3 s h) (add 1613 (c222 s h eq) (add 1569 (c460 s h eq) (add 1641 (c484 s h eq) (add 1571 (c543 s h eq) (add 1605 (c544 s h eq) (add 1655 (c554 s h eq) (add 1653 (c592 s h eq) (add 1580 (c579 s h eq) (add 1557 (c6 s h) (add 1607 (c211 s h eq) (add 1649 (c216 s h eq) (add 1643 (c215 s h eq) (add 1559 (c206 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c849 : Cut (present s) (2^801 ||| 2^832) (2^1654 ||| 2^1642 ||| 2^1558 ||| 2^941 ||| 2^857 ||| 2^851 ||| 2^845 ||| 2^833) := propagate (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1594 (c125 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1037 (c108 s h eq) (add 917 (c80 s h eq) (add 809 (c63 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c69 s h eq) (add 2387 (c180 s h eq) (add 854 (c72 s h eq) (add 2393 (c181 s h eq) (add 1013 (c103 s h eq) (add 989 (c96 s h eq) (add 1606 (c549 s h eq) (add 1600 (c548 s h eq) (add 1582 (c547 s h eq) (add 1034 (c336 s h eq) (add 1570 (c303 s h eq) (add 803 (c540 s h eq) (add 1747 (c7 s h) (add 893 (c5 s h) (add 0 (c512 s h eq) (nil (present s))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c850 : Cut (present s) (2^1032) (2^1746 ||| 2^1599) := propagate (add 1575 (c120 s h eq) (add 1578 (c122 s h eq) (add 1965 (c174 s h eq) (add 1593 (c124 s h eq) (add 1602 (c126 s h eq) (add 1737 (c150 s h eq) (add 1743 (c153 s h eq) (add 1749 (c156 s h eq) (add 2037 (c175 s h eq) (add 1647 (c132 s h eq) (add 1650 (c134 s h eq) (add 1557 (c305 s h eq) (add 1569 (c462 s h eq) (add 1641 (c503 s h eq) (add 1581 (c664 s h eq) (add 1605 (c666 s h eq) (add 1653 (c667 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c851 : Cut (present s) (2^512 ||| 2^832) (2^450 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 555 (c841 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 1035 (c106 s h eq) (add 915 (c79 s h eq) (add 807 (c62 s h eq) (add 936 (c85 s h eq) (add 1323 (c118 s h eq) (add 825 (c65 s h eq) (add 846 (c68 s h eq) (add 1233 (c116 s h eq) (add 852 (c70 s h eq) (add 1011 (c101 s h eq) (add 987 (c94 s h eq) (add 679 (c764 s h eq) (add 696 (c658 s h eq) (add 1746 (c597 s h eq) (add 855 (c393 s h eq) (add 831 (c240 s h eq) (add 417 (c253 s h eq) (add 429 (c254 s h eq) (add 465 (c256 s h eq) (add 474 (c257 s h eq) (add 489 (c258 s h eq) (add 507 (c259 s h eq) (add 510 (c260 s h eq) (add 513 (c261 s h eq) (add 678 (c265 s h eq) (add 1599 (c589 s h eq) (add 490 (c671 s h eq) (add 508 (c689 s h eq) (add 511 (c705 s h eq) (add 514 (c729 s h eq) (add 697 (c797 s h eq) (add 463 (c1 s h) (add 849 (c525 s h eq) (add 939 (c527 s h eq) (add 833 (c528 s h eq) (add 851 (c529 s h eq) (add 857 (c530 s h eq) (add 941 (c531 s h eq) (add 1577 (c534 s h eq) (add 462 (c538 s h eq) (add 1595 (c551 s h eq) (add 1619 (c552 s h eq) (add 1631 (c553 s h eq) (add 501 (c611 s h eq) (add 648 (c617 s h eq) (add 459 (c620 s h eq) (add 1654 (c655 s h eq) (add 405 (c580 s h eq) (add 426 (c581 s h eq) (add 468 (c621 s h eq) (add 594 (c0 s h) (add 843 (c328 s h eq) (add 845 (c432 s h eq) (add 891 (c847 s h eq) (add 1558 (c848 s h eq) (add 1032 (c850 s h eq) (add 801 (c3 s h) (add 1642 (c342 s h eq) (add 0 (c849 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c852 : Cut (present s) (2^594 ||| 2^832) (2^515 ||| 2^512 ||| 2^509 ||| 2^464) := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 698 (c546 s h eq) (add 680 (c545 s h eq) (add 491 (c576 s h eq) (add 428 (c616 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c853 : Cut (present s) (2^491) (2^697 ||| 2^679 ||| 2^463 ||| 2^427) := propagate (add 508 (c687 s h eq) (add 0 (c844 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c854 : Cut (present s) (2^509) (2^696 ||| 2^648 ||| 2^468 ||| 2^429 ||| 2^426 ||| 2^417 ||| 2^405) := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 555 (c841 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 459 (c362 s h eq) (add 462 (c363 s h eq) (add 465 (c364 s h eq) (add 474 (c365 s h eq) (add 489 (c366 s h eq) (add 501 (c367 s h eq) (add 507 (c368 s h eq) (add 510 (c369 s h eq) (add 513 (c370 s h eq) (add 594 (c372 s h eq) (add 678 (c374 s h eq) (add 450 (c0 s h) (add 0 (c361 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c855 : Cut (present s) (2^832 ||| 2^1599) (2^697) := propagate (add 500 (c16 s h eq) (add 608 (c45 s h eq) (add 2051 (c176 s h eq) (add 704 (c57 s h eq) (add 560 (c37 s h eq) (add 554 (c34 s h eq) (add 419 (c10 s h eq) (add 536 (c28 s h eq) (add 524 (c23 s h eq) (add 2060 (c177 s h eq) (add 518 (c19 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 555 (c841 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 680 (c545 s h eq) (add 698 (c546 s h eq) (add 428 (c584 s h eq) (add 515 (c660 s h eq) (add 679 (c764 s h eq) (add 427 (c186 s h eq) (add 464 (c829 s h eq) (add 512 (c589 s h eq) (add 696 (c658 s h eq) (add 405 (c585 s h eq) (add 417 (c586 s h eq) (add 426 (c587 s h eq) (add 429 (c588 s h eq) (add 648 (c591 s h eq) (add 468 (c645 s h eq) (add 509 (c854 s h eq) (add 491 (c2 s h) (add 514 (c727 s h eq) (add 678 (c578 s h eq) (add 513 (c574 s h eq) (add 501 (c573 s h eq) (add 489 (c572 s h eq) (add 474 (c571 s h eq) (add 465 (c569 s h eq) (add 459 (c568 s h eq) (add 507 (c502 s h eq) (add 510 (c434 s h eq) (add 594 (c852 s h eq) (add 463 (c853 s h eq) (add 450 (c843 s h eq) (add 462 (c538 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c856 : Cut (present s) (2^832 ||| 2^1599) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 679 (c764 s h eq) (add 696 (c658 s h eq) (add 698 (c546 s h eq) (add 680 (c545 s h eq) (add 427 (c186 s h eq) (add 428 (c584 s h eq) (add 405 (c585 s h eq) (add 417 (c586 s h eq) (add 426 (c587 s h eq) (add 429 (c588 s h eq) (add 648 (c591 s h eq) (add 468 (c645 s h eq) (add 515 (c660 s h eq) (add 512 (c589 s h eq) (add 464 (c829 s h eq) (add 509 (c854 s h eq) (add 491 (c2 s h) (add 697 (c855 s h eq) (add 0 (c796 s h eq) (nil (present s)))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c857 : Cut (present s) (2^491 ||| 2^832) 0 := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 555 (c841 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 679 (c764 s h eq) (add 696 (c658 s h eq) (add 427 (c183 s h eq) (add 510 (c434 s h eq) (add 507 (c502 s h eq) (add 405 (c564 s h eq) (add 417 (c565 s h eq) (add 426 (c566 s h eq) (add 429 (c567 s h eq) (add 459 (c568 s h eq) (add 465 (c569 s h eq) (add 468 (c570 s h eq) (add 474 (c571 s h eq) (add 489 (c572 s h eq) (add 501 (c573 s h eq) (add 513 (c574 s h eq) (add 594 (c576 s h eq) (add 648 (c577 s h eq) (add 678 (c578 s h eq) (add 514 (c727 s h eq) (add 697 (c796 s h eq) (add 463 (c853 s h eq) (add 450 (c843 s h eq) (add 462 (c538 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c858 : Cut (present s) (2^832) (2^697 ||| 2^648 ||| 2^594 ||| 2^513 ||| 2^468 ||| 2^462 ||| 2^450 ||| 2^429 ||| 2^427 ||| 2^426 ||| 2^417 ||| 2^405) := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 555 (c841 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 512 (c851 s h eq) (add 679 (c764 s h eq) (add 464 (c829 s h eq) (add 696 (c658 s h eq) (add 509 (c854 s h eq) (add 491 (c857 s h eq) (add 698 (c546 s h eq) (add 680 (c545 s h eq) (add 428 (c827 s h eq) (add 515 (c2 s h) (add 459 (c380 s h eq) (add 465 (c382 s h eq) (add 489 (c383 s h eq) (add 501 (c384 s h eq) (add 507 (c385 s h eq) (add 510 (c386 s h eq) (add 490 (c672 s h eq) (add 508 (c690 s h eq) (add 511 (c706 s h eq) (add 514 (c730 s h eq) (add 463 (c1 s h) (add 474 (c627 s h eq) (add 678 (c628 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c859 : Cut (present s) (2^513 ||| 2^832) (2^697 ||| 2^512 ||| 2^509 ||| 2^427) := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 679 (c764 s h eq) (add 464 (c829 s h eq) (add 491 (c857 s h eq) (add 698 (c546 s h eq) (add 680 (c545 s h eq) (add 515 (c387 s h eq) (add 490 (c682 s h eq) (add 508 (c700 s h eq) (add 511 (c716 s h eq) (add 514 (c740 s h eq) (add 428 (c2 s h) (add 463 (c1 s h) (add 0 (c614 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c860 : Cut (present s) (2^462 ||| 2^515) (2^697 ||| 2^679 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 514 (c730 s h eq) (add 511 (c706 s h eq) (add 490 (c672 s h eq) (add 463 (c538 s h eq) (add 508 (c696 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c861 : Cut (present s) (2^832) (2^697 ||| 2^648 ||| 2^468 ||| 2^450 ||| 2^429 ||| 2^427 ||| 2^426 ||| 2^417 ||| 2^405) := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 679 (c764 s h eq) (add 464 (c829 s h eq) (add 696 (c658 s h eq) (add 509 (c854 s h eq) (add 491 (c857 s h eq) (add 698 (c546 s h eq) (add 680 (c545 s h eq) (add 512 (c851 s h eq) (add 513 (c859 s h eq) (add 428 (c827 s h eq) (add 515 (c2 s h) (add 462 (c860 s h eq) (add 594 (c389 s h eq) (add 0 (c858 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c862 : Cut (present s) (2^515) (2^697 ||| 2^679 ||| 2^508 ||| 2^463 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 490 (c672 s h eq) (add 511 (c706 s h eq) (add 514 (c730 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c863 : Cut (present s) (2^832) (2^697 ||| 2^648 ||| 2^468 ||| 2^429 ||| 2^427 ||| 2^426 ||| 2^417 ||| 2^405) := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 679 (c764 s h eq) (add 464 (c829 s h eq) (add 696 (c658 s h eq) (add 509 (c854 s h eq) (add 491 (c857 s h eq) (add 698 (c546 s h eq) (add 680 (c545 s h eq) (add 450 (c861 s h eq) (add 463 (c537 s h eq) (add 508 (c694 s h eq) (add 428 (c819 s h eq) (add 515 (c862 s h eq) (add 512 (c2 s h) (add 490 (c671 s h eq) (add 511 (c705 s h eq) (add 514 (c729 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c864 : Cut (present s) (2^697 ||| 2^832) 0 := propagate (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1594 (c125 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1606 (c549 s h eq) (add 1600 (c548 s h eq) (add 1582 (c547 s h eq) (add 1558 (c798 s h eq) (add 1570 (c799 s h eq) (add 1642 (c803 s h eq) (add 1654 (c804 s h eq) (add 1747 (c805 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c865 : Cut (present s) (2^513 ||| 2^832) (2^509 ||| 2^464 ||| 2^428) := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 491 (c857 s h eq) (add 698 (c546 s h eq) (add 680 (c545 s h eq) (add 512 (c261 s h eq) (add 515 (c387 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c866 : Cut (present s) (2^515) 328759747960902040467023837611751608737329820157340646485864231661259263049453417982376737553629890816520072920771666725264606401835315998719078807335169207401744576976417968019543211331809459465730620787785728 := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 555 (c841 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 459 (c380 s h eq) (add 501 (c384 s h eq) (add 507 (c385 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c867 : Cut (present s) (2^832) (2^648 ||| 2^468 ||| 2^450 ||| 2^429 ||| 2^426 ||| 2^417 ||| 2^405) := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 555 (c841 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 696 (c658 s h eq) (add 509 (c854 s h eq) (add 697 (c864 s h eq) (add 427 (c863 s h eq) (add 428 (c182 s h eq) (add 464 (c830 s h eq) (add 513 (c865 s h eq) (add 510 (c846 s h eq) (add 462 (c845 s h eq) (add 465 (c323 s h eq) (add 678 (c300 s h eq) (add 594 (c298 s h eq) (add 489 (c250 s h eq) (add 474 (c249 s h eq) (add 491 (c857 s h eq) (add 698 (c546 s h eq) (add 680 (c545 s h eq) (add 515 (c866 s h eq) (add 512 (c2 s h) (add 507 (c259 s h eq) (add 459 (c324 s h eq) (add 501 (c326 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c868 : Cut (present s) (2^832) (2^648 ||| 2^468 ||| 2^429 ||| 2^426 ||| 2^417 ||| 2^405) := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 697 (c864 s h eq) (add 491 (c857 s h eq) (add 696 (c658 s h eq) (add 698 (c546 s h eq) (add 680 (c545 s h eq) (add 509 (c854 s h eq) (add 427 (c863 s h eq) (add 428 (c182 s h eq) (add 464 (c830 s h eq) (add 450 (c867 s h eq) (add 512 (c255 s h eq) (add 515 (c379 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c869 : Cut (present s) (2^417 ||| 2^832) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 491 (c857 s h eq) (add 698 (c546 s h eq) (add 680 (c545 s h eq) (add 512 (c253 s h eq) (add 464 (c287 s h eq) (add 509 (c359 s h eq) (add 515 (c377 s h eq) (add 428 (c603 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c870 : Cut (present s) (2^468 ||| 2^515 ||| 2^832) 0 := propagate (add 427 (c248 s h eq) (add 697 (c864 s h eq) (add 679 (c764 s h eq) (add 508 (c690 s h eq) (add 463 (c862 s h eq) (add 0 (c626 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c871 : Cut (present s) (2^468 ||| 2^509 ||| 2^832) 0 := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 490 (c679 s h eq) (add 427 (c248 s h eq) (add 697 (c864 s h eq) (add 679 (c764 s h eq) (add 463 (c522 s h eq) (add 508 (c688 s h eq) (add 511 (c704 s h eq) (add 514 (c728 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c872 : Cut (present s) (2^468 ||| 2^832) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 697 (c864 s h eq) (add 491 (c857 s h eq) (add 679 (c764 s h eq) (add 698 (c546 s h eq) (add 680 (c545 s h eq) (add 427 (c248 s h eq) (add 428 (c608 s h eq) (add 490 (c679 s h eq) (add 464 (c829 s h eq) (add 515 (c870 s h eq) (add 509 (c871 s h eq) (add 512 (c2 s h) (add 508 (c689 s h eq) (add 511 (c705 s h eq) (add 514 (c729 s h eq) (add 463 (c621 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c873 : Cut (present s) (2^405 ||| 2^427 ||| 2^832) 0 := propagate (add 1575 (c120 s h eq) (add 1578 (c122 s h eq) (add 1965 (c174 s h eq) (add 1593 (c124 s h eq) (add 1602 (c126 s h eq) (add 1737 (c150 s h eq) (add 1743 (c153 s h eq) (add 1749 (c156 s h eq) (add 2037 (c175 s h eq) (add 1647 (c132 s h eq) (add 1650 (c134 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1594 (c125 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1605 (c659 s h eq) (add 1641 (c487 s h eq) (add 1569 (c465 s h eq) (add 1747 (c456 s h eq) (add 1642 (c356 s h eq) (add 1570 (c317 s h eq) (add 1599 (c856 s h eq) (add 1746 (c597 s h eq) (add 1606 (c549 s h eq) (add 1600 (c548 s h eq) (add 1582 (c547 s h eq) (add 1581 (c185 s h eq) (add 1653 (c188 s h eq) (add 1654 (c192 s h eq) (add 1557 (c6 s h) (add 1558 (c7 s h) (add 0 (c221 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c874 : Cut (present s) (2^405 ||| 2^512 ||| 2^832) 0 := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 427 (c873 s h eq) (add 514 (c733 s h eq) (add 508 (c693 s h eq) (add 490 (c675 s h eq) (add 697 (c864 s h eq) (add 679 (c764 s h eq) (add 511 (c705 s h eq) (add 463 (c580 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c875 : Cut (present s) (2^405 ||| 2^832) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 697 (c864 s h eq) (add 491 (c857 s h eq) (add 679 (c764 s h eq) (add 698 (c546 s h eq) (add 680 (c545 s h eq) (add 509 (c358 s h eq) (add 515 (c376 s h eq) (add 427 (c873 s h eq) (add 464 (c829 s h eq) (add 512 (c874 s h eq) (add 428 (c2 s h) (add 513 (c859 s h eq) (add 0 (c827 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c876 : Cut (present s) (2^426 ||| 2^515 ||| 2^832) 0 := propagate (add 427 (c200 s h eq) (add 697 (c864 s h eq) (add 679 (c764 s h eq) (add 508 (c690 s h eq) (add 463 (c625 s h eq) (add 0 (c862 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c877 : Cut (present s) (2^426 ||| 2^509 ||| 2^832) 0 := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 490 (c676 s h eq) (add 427 (c200 s h eq) (add 697 (c864 s h eq) (add 679 (c764 s h eq) (add 463 (c522 s h eq) (add 508 (c688 s h eq) (add 511 (c704 s h eq) (add 514 (c728 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c878 : Cut (present s) (2^426 ||| 2^832) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 697 (c864 s h eq) (add 491 (c857 s h eq) (add 679 (c764 s h eq) (add 698 (c546 s h eq) (add 680 (c545 s h eq) (add 427 (c200 s h eq) (add 428 (c604 s h eq) (add 490 (c676 s h eq) (add 464 (c829 s h eq) (add 515 (c876 s h eq) (add 509 (c877 s h eq) (add 512 (c2 s h) (add 508 (c689 s h eq) (add 511 (c705 s h eq) (add 514 (c729 s h eq) (add 463 (c581 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c879 : Cut (present s) (2^429 ||| 2^832) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 491 (c857 s h eq) (add 698 (c546 s h eq) (add 680 (c545 s h eq) (add 512 (c254 s h eq) (add 464 (c288 s h eq) (add 509 (c360 s h eq) (add 515 (c378 s h eq) (add 428 (c605 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c880 : Cut (present s) (2^427 ||| 2^832 ||| 2^1558 ||| 2^1569) 0 := propagate (add 1664 (c138 s h eq) (add 1796 (c169 s h eq) (add 1670 (c139 s h eq) (add 1673 (c140 s h eq) (add 2060 (c177 s h eq) (add 1676 (c141 s h eq) (add 1679 (c142 s h eq) (add 1685 (c143 s h eq) (add 1688 (c144 s h eq) (add 1691 (c145 s h eq) (add 1694 (c146 s h eq) (add 1697 (c147 s h eq) (add 1700 (c148 s h eq) (add 1829 (c832 s h eq) (add 1703 (c149 s h eq) (add 1832 (c170 s h eq) (add 1835 (c171 s h eq) (add 1838 (c172 s h eq) (add 1841 (c173 s h eq) (add 1604 (c128 s h eq) (add 1739 (c152 s h eq) (add 2387 (c180 s h eq) (add 1616 (c129 s h eq) (add 1745 (c155 s h eq) (add 2051 (c176 s h eq) (add 1622 (c130 s h eq) (add 1751 (c158 s h eq) (add 2393 (c181 s h eq) (add 1628 (c131 s h eq) (add 1757 (c159 s h eq) (add 1760 (c160 s h eq) (add 1763 (c161 s h eq) (add 1766 (c162 s h eq) (add 1769 (c163 s h eq) (add 1772 (c164 s h eq) (add 1775 (c165 s h eq) (add 1652 (c136 s h eq) (add 1781 (c166 s h eq) (add 1787 (c168 s h eq) (add 1784 (c167 s h eq) (add 1661 (c137 s h eq) (add 1790 (c483 s h eq) (add 1583 (c198 s h eq) (add 1580 (c197 s h eq) (add 1577 (c196 s h eq) (add 426 (c878 s h eq) (add 405 (c875 s h eq) (add 468 (c872 s h eq) (add 417 (c869 s h eq) (add 429 (c879 s h eq) (add 648 (c868 s h eq) (add 1643 (c653 s h eq) (add 1613 (c264 s h eq) (add 1748 (c556 s h eq) (add 1667 (c555 s h eq) (add 1625 (c429 s h eq) (add 1601 (c319 s h eq) (add 1571 (c464 s h eq) (add 1559 (c467 s h eq) (add 1607 (c468 s h eq) (add 1631 (c469 s h eq) (add 1655 (c470 s h eq) (add 1595 (c474 s h eq) (add 1619 (c475 s h eq) (add 1649 (c476 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c881 : Cut (present s) (2^427 ||| 2^832 ||| 2^1558) 0 := propagate (add 1575 (c120 s h eq) (add 1578 (c122 s h eq) (add 1965 (c174 s h eq) (add 1593 (c124 s h eq) (add 1602 (c126 s h eq) (add 1737 (c150 s h eq) (add 1743 (c153 s h eq) (add 1749 (c156 s h eq) (add 2037 (c175 s h eq) (add 1647 (c132 s h eq) (add 1650 (c134 s h eq) (add 1664 (c138 s h eq) (add 1796 (c169 s h eq) (add 1670 (c139 s h eq) (add 1673 (c140 s h eq) (add 2060 (c177 s h eq) (add 1676 (c141 s h eq) (add 1679 (c142 s h eq) (add 1685 (c143 s h eq) (add 1688 (c144 s h eq) (add 1691 (c145 s h eq) (add 1694 (c146 s h eq) (add 1697 (c147 s h eq) (add 1700 (c148 s h eq) (add 1829 (c832 s h eq) (add 1703 (c149 s h eq) (add 1832 (c170 s h eq) (add 1835 (c171 s h eq) (add 1838 (c172 s h eq) (add 1841 (c173 s h eq) (add 1604 (c128 s h eq) (add 1739 (c152 s h eq) (add 2387 (c180 s h eq) (add 1616 (c129 s h eq) (add 1745 (c155 s h eq) (add 2051 (c176 s h eq) (add 1622 (c130 s h eq) (add 1751 (c158 s h eq) (add 2393 (c181 s h eq) (add 1628 (c131 s h eq) (add 1757 (c159 s h eq) (add 1760 (c160 s h eq) (add 1763 (c161 s h eq) (add 1766 (c162 s h eq) (add 1769 (c163 s h eq) (add 1772 (c164 s h eq) (add 1775 (c165 s h eq) (add 1652 (c136 s h eq) (add 1781 (c166 s h eq) (add 1787 (c168 s h eq) (add 1784 (c167 s h eq) (add 1661 (c137 s h eq) (add 1790 (c483 s h eq) (add 1583 (c198 s h eq) (add 1580 (c197 s h eq) (add 1577 (c196 s h eq) (add 1653 (c188 s h eq) (add 1605 (c187 s h eq) (add 1581 (c185 s h eq) (add 426 (c878 s h eq) (add 405 (c875 s h eq) (add 468 (c872 s h eq) (add 417 (c869 s h eq) (add 429 (c879 s h eq) (add 648 (c868 s h eq) (add 1643 (c653 s h eq) (add 1557 (c583 s h eq) (add 1613 (c264 s h eq) (add 1599 (c856 s h eq) (add 1746 (c597 s h eq) (add 1748 (c556 s h eq) (add 1667 (c555 s h eq) (add 1625 (c429 s h eq) (add 1601 (c319 s h eq) (add 1569 (c880 s h eq) (add 1641 (c6 s h) (add 1571 (c489 s h eq) (add 1649 (c495 s h eq) (add 1655 (c496 s h eq) (add 1559 (c488 s h eq) (add 1607 (c491 s h eq) (add 1595 (c490 s h eq) (add 1619 (c492 s h eq) (add 1631 (c493 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c882 : Cut (present s) (2^427 ||| 2^832 ||| 2^1571) (2^1642) := propagate (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1594 (c125 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1558 (c881 s h eq) (add 1654 (c192 s h eq) (add 1606 (c549 s h eq) (add 1600 (c548 s h eq) (add 1582 (c547 s h eq) (add 1570 (c307 s h eq) (add 1747 (c445 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c883 : Cut (present s) (2^427 ||| 2^832 ||| 2^1559 ||| 2^1641) 0 := propagate (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1594 (c125 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1642 (c486 s h eq) (add 1558 (c881 s h eq) (add 1654 (c192 s h eq) (add 1606 (c549 s h eq) (add 1600 (c548 s h eq) (add 1582 (c547 s h eq) (add 1570 (c504 s h eq) (add 1747 (c508 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c884 : Cut (present s) (2^427 ||| 2^832 ||| 2^1607 ||| 2^1641) 0 := propagate (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1594 (c125 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1642 (c486 s h eq) (add 1558 (c881 s h eq) (add 1654 (c192 s h eq) (add 1606 (c549 s h eq) (add 1600 (c548 s h eq) (add 1582 (c547 s h eq) (add 1570 (c506 s h eq) (add 1747 (c510 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c885 : Cut (present s) (2^427 ||| 2^832 ||| 2^1595 ||| 2^1641) 0 := propagate (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1594 (c125 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1642 (c486 s h eq) (add 1558 (c881 s h eq) (add 1654 (c192 s h eq) (add 1606 (c549 s h eq) (add 1600 (c548 s h eq) (add 1582 (c547 s h eq) (add 1747 (c509 s h eq) (add 1570 (c505 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c886 : Cut (present s) (2^427 ||| 2^832 ||| 2^1619) (2^1642) := propagate (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1594 (c125 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1558 (c881 s h eq) (add 1654 (c192 s h eq) (add 1606 (c549 s h eq) (add 1600 (c548 s h eq) (add 1582 (c547 s h eq) (add 1570 (c310 s h eq) (add 1747 (c449 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c887 : Cut (present s) (2^427 ||| 2^832 ||| 2^1641) 0 := propagate (add 1664 (c138 s h eq) (add 1796 (c169 s h eq) (add 1670 (c139 s h eq) (add 1673 (c140 s h eq) (add 2060 (c177 s h eq) (add 1676 (c141 s h eq) (add 1679 (c142 s h eq) (add 1685 (c143 s h eq) (add 1688 (c144 s h eq) (add 1691 (c145 s h eq) (add 1694 (c146 s h eq) (add 1697 (c147 s h eq) (add 1700 (c148 s h eq) (add 1829 (c832 s h eq) (add 1703 (c149 s h eq) (add 1832 (c170 s h eq) (add 1835 (c171 s h eq) (add 1838 (c172 s h eq) (add 1841 (c173 s h eq) (add 1604 (c128 s h eq) (add 1739 (c152 s h eq) (add 2387 (c180 s h eq) (add 1616 (c129 s h eq) (add 1745 (c155 s h eq) (add 2051 (c176 s h eq) (add 1622 (c130 s h eq) (add 1751 (c158 s h eq) (add 2393 (c181 s h eq) (add 1628 (c131 s h eq) (add 1757 (c159 s h eq) (add 1760 (c160 s h eq) (add 1763 (c161 s h eq) (add 1766 (c162 s h eq) (add 1769 (c163 s h eq) (add 1772 (c164 s h eq) (add 1775 (c165 s h eq) (add 1652 (c136 s h eq) (add 1781 (c166 s h eq) (add 1787 (c168 s h eq) (add 1784 (c167 s h eq) (add 1661 (c137 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1594 (c125 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1558 (c881 s h eq) (add 1790 (c483 s h eq) (add 1583 (c198 s h eq) (add 1580 (c197 s h eq) (add 1577 (c196 s h eq) (add 1654 (c192 s h eq) (add 426 (c878 s h eq) (add 405 (c875 s h eq) (add 468 (c872 s h eq) (add 417 (c869 s h eq) (add 429 (c879 s h eq) (add 648 (c868 s h eq) (add 1643 (c653 s h eq) (add 1613 (c264 s h eq) (add 1748 (c556 s h eq) (add 1667 (c555 s h eq) (add 1606 (c549 s h eq) (add 1600 (c548 s h eq) (add 1582 (c547 s h eq) (add 1625 (c429 s h eq) (add 1601 (c319 s h eq) (add 1642 (c486 s h eq) (add 1649 (c495 s h eq) (add 1655 (c496 s h eq) (add 1571 (c882 s h eq) (add 1559 (c883 s h eq) (add 1607 (c884 s h eq) (add 1595 (c885 s h eq) (add 1619 (c886 s h eq) (add 1631 (c8 s h) (add 1570 (c311 s h eq) (add 1747 (c451 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c888 : Cut (present s) (2^427 ||| 2^832) 0 := propagate (add 1575 (c120 s h eq) (add 1578 (c122 s h eq) (add 1965 (c174 s h eq) (add 1593 (c124 s h eq) (add 1602 (c126 s h eq) (add 1737 (c150 s h eq) (add 1743 (c153 s h eq) (add 1749 (c156 s h eq) (add 2037 (c175 s h eq) (add 1647 (c132 s h eq) (add 1650 (c134 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1594 (c125 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1664 (c138 s h eq) (add 1796 (c169 s h eq) (add 1670 (c139 s h eq) (add 1673 (c140 s h eq) (add 2060 (c177 s h eq) (add 1676 (c141 s h eq) (add 1679 (c142 s h eq) (add 1685 (c143 s h eq) (add 1688 (c144 s h eq) (add 1691 (c145 s h eq) (add 1694 (c146 s h eq) (add 1697 (c147 s h eq) (add 1700 (c148 s h eq) (add 1829 (c832 s h eq) (add 1703 (c149 s h eq) (add 1832 (c170 s h eq) (add 1835 (c171 s h eq) (add 1838 (c172 s h eq) (add 1841 (c173 s h eq) (add 1604 (c128 s h eq) (add 1739 (c152 s h eq) (add 2387 (c180 s h eq) (add 1616 (c129 s h eq) (add 1745 (c155 s h eq) (add 2051 (c176 s h eq) (add 1622 (c130 s h eq) (add 1751 (c158 s h eq) (add 2393 (c181 s h eq) (add 1628 (c131 s h eq) (add 1757 (c159 s h eq) (add 1760 (c160 s h eq) (add 1763 (c161 s h eq) (add 1766 (c162 s h eq) (add 1769 (c163 s h eq) (add 1772 (c164 s h eq) (add 1775 (c165 s h eq) (add 1652 (c136 s h eq) (add 1781 (c166 s h eq) (add 1787 (c168 s h eq) (add 1784 (c167 s h eq) (add 1661 (c137 s h eq) (add 426 (c878 s h eq) (add 405 (c875 s h eq) (add 468 (c872 s h eq) (add 417 (c869 s h eq) (add 429 (c879 s h eq) (add 648 (c868 s h eq) (add 1643 (c653 s h eq) (add 1557 (c583 s h eq) (add 1613 (c264 s h eq) (add 1599 (c856 s h eq) (add 1746 (c597 s h eq) (add 1748 (c556 s h eq) (add 1667 (c555 s h eq) (add 1606 (c549 s h eq) (add 1600 (c548 s h eq) (add 1582 (c547 s h eq) (add 1625 (c429 s h eq) (add 1601 (c319 s h eq) (add 1581 (c185 s h eq) (add 1605 (c187 s h eq) (add 1653 (c188 s h eq) (add 1654 (c192 s h eq) (add 1577 (c196 s h eq) (add 1580 (c197 s h eq) (add 1583 (c198 s h eq) (add 1790 (c483 s h eq) (add 1558 (c881 s h eq) (add 1641 (c887 s h eq) (add 1569 (c6 s h) (add 1570 (c463 s h eq) (add 1571 (c464 s h eq) (add 1747 (c466 s h eq) (add 1631 (c469 s h eq) (add 1655 (c470 s h eq) (add 1619 (c475 s h eq) (add 1649 (c476 s h eq) (add 1642 (c7 s h) (add 1595 (c481 s h eq) (add 1559 (c471 s h eq) (add 1607 (c472 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c889 : Cut (present s) (2^490 ||| 2^832) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 426 (c878 s h eq) (add 405 (c875 s h eq) (add 468 (c872 s h eq) (add 417 (c869 s h eq) (add 429 (c879 s h eq) (add 648 (c868 s h eq) (add 515 (c390 s h eq) (add 509 (c373 s h eq) (add 464 (c299 s h eq) (add 491 (c857 s h eq) (add 698 (c546 s h eq) (add 680 (c545 s h eq) (add 428 (c668 s h eq) (add 512 (c671 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c890 : Cut (present s) (2^832) 0 := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 680 (c545 s h eq) (add 698 (c546 s h eq) (add 679 (c764 s h eq) (add 491 (c857 s h eq) (add 697 (c864 s h eq) (add 417 (c869 s h eq) (add 468 (c872 s h eq) (add 405 (c875 s h eq) (add 426 (c878 s h eq) (add 429 (c879 s h eq) (add 648 (c868 s h eq) (add 464 (c299 s h eq) (add 509 (c373 s h eq) (add 515 (c390 s h eq) (add 463 (c617 s h eq) (add 508 (c701 s h eq) (add 514 (c741 s h eq) (add 427 (c888 s h eq) (add 490 (c889 s h eq) (add 511 (c1 s h) (add 512 (c705 s h eq) (add 428 (c717 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c891 : Cut (present s) (2^511) (2^697 ||| 2^515 ||| 2^491 ||| 2^464) := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 509 (c704 s h eq) (add 512 (c705 s h eq) (add 680 (c707 s h eq) (add 698 (c708 s h eq) (add 513 (c716 s h eq) (add 428 (c2 s h) (add 0 (c827 s h eq) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c892 : Cut (present s) (2^490) (2^515 ||| 2^491 ||| 2^464) := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 428 (c668 s h eq) (add 509 (c670 s h eq) (add 512 (c671 s h eq) (add 680 (c673 s h eq) (add 698 (c674 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c893 : Cut (present s) 0 (2^697 ||| 2^679 ||| 2^508 ||| 2^463 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 418 (c9 s h eq) (add 553 (c33 s h eq) (add 1327 (c119 s h eq) (add 559 (c36 s h eq) (add 1282 (c117 s h eq) (add 703 (c56 s h eq) (add 607 (c44 s h eq) (add 499 (c15 s h eq) (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 491 (c853 s h eq) (add 464 (c829 s h eq) (add 515 (c862 s h eq) (add 511 (c891 s h eq) (add 490 (c892 s h eq) (add 514 (c1 s h) (add 509 (c728 s h eq) (add 512 (c729 s h eq) (add 680 (c731 s h eq) (add 698 (c732 s h eq) (add 513 (c740 s h eq) (add 428 (c2 s h) (add 0 (c827 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c894 : Cut (present s) 0 (2^697 ||| 2^679 ||| 2^463 ||| 2^427) := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 464 (c829 s h eq) (add 491 (c853 s h eq) (add 508 (c893 s h eq) (add 509 (c688 s h eq) (add 512 (c689 s h eq) (add 515 (c690 s h eq) (add 680 (c691 s h eq) (add 698 (c692 s h eq) (add 513 (c700 s h eq) (add 428 (c2 s h) (add 0 (c827 s h eq) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c895 : Cut (present s) (2^428 ||| 2^463) (2^697) := propagate (add 513 (c614 s h eq) (add 0 (c827 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c896 : Cut (present s) (2^463 ||| 2^680) 0 := propagate (add 1037 (c108 s h eq) (add 917 (c80 s h eq) (add 809 (c63 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c69 s h eq) (add 2387 (c180 s h eq) (add 854 (c72 s h eq) (add 2393 (c181 s h eq) (add 1013 (c103 s h eq) (add 989 (c96 s h eq) (add 941 (c531 s h eq) (add 857 (c530 s h eq) (add 851 (c529 s h eq) (add 833 (c528 s h eq) (add 845 (c235 s h eq) (add 1034 (c330 s h eq) (add 893 (c404 s h eq) (add 803 (c631 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c897 : Cut (present s) (2^463 ||| 2^515) 0 := propagate (add 474 (c627 s h eq) (add 696 (c619 s h eq) (add 648 (c617 s h eq) (add 465 (c539 s h eq) (add 462 (c538 s h eq) (add 450 (c537 s h eq) (add 429 (c536 s h eq) (add 417 (c535 s h eq) (add 405 (c376 s h eq) (add 489 (c383 s h eq) (add 510 (c386 s h eq) (add 513 (c387 s h eq) (add 594 (c389 s h eq) (add 426 (c625 s h eq) (add 468 (c626 s h eq) (add 678 (c628 s h eq) (add 0 (c866 s h eq) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c898 : Cut (present s) (2^463 ||| 2^512 ||| 2^803) 0 := propagate (add 630 (c49 s h eq) (add 2037 (c175 s h eq) (add 498 (c14 s h eq) (add 495 (c13 s h eq) (add 618 (c48 s h eq) (add 612 (c47 s h eq) (add 609 (c46 s h eq) (add 606 (c43 s h eq) (add 603 (c42 s h eq) (add 726 (c61 s h eq) (add 720 (c60 s h eq) (add 585 (c41 s h eq) (add 708 (c59 s h eq) (add 705 (c58 s h eq) (add 702 (c55 s h eq) (add 699 (c54 s h eq) (add 570 (c40 s h eq) (add 441 (c12 s h eq) (add 564 (c39 s h eq) (add 561 (c38 s h eq) (add 558 (c35 s h eq) (add 684 (c53 s h eq) (add 555 (c841 s h eq) (add 681 (c52 s h eq) (add 552 (c32 s h eq) (add 423 (c11 s h eq) (add 1965 (c174 s h eq) (add 675 (c51 s h eq) (add 546 (c31 s h eq) (add 540 (c30 s h eq) (add 537 (c29 s h eq) (add 534 (c26 s h eq) (add 531 (c25 s h eq) (add 654 (c50 s h eq) (add 525 (c24 s h eq) (add 522 (c21 s h eq) (add 519 (c20 s h eq) (add 516 (c17 s h eq) (add 1035 (c106 s h eq) (add 915 (c79 s h eq) (add 807 (c62 s h eq) (add 936 (c85 s h eq) (add 1323 (c118 s h eq) (add 825 (c65 s h eq) (add 846 (c68 s h eq) (add 1233 (c116 s h eq) (add 852 (c70 s h eq) (add 1011 (c101 s h eq) (add 987 (c94 s h eq) (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1036 (c107 s h eq) (add 1039 (c109 s h eq) (add 1042 (c110 s h eq) (add 1045 (c111 s h eq) (add 919 (c81 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 832 (c890 s h eq) (add 937 (c86 s h eq) (add 2350 (c178 s h eq) (add 811 (c64 s h eq) (add 1327 (c119 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 1282 (c117 s h eq) (add 952 (c91 s h eq) (add 1081 (c112 s h eq) (add 1084 (c113 s h eq) (add 835 (c67 s h eq) (add 2374 (c179 s h eq) (add 970 (c92 s h eq) (add 976 (c93 s h eq) (add 1105 (c114 s h eq) (add 1108 (c115 s h eq) (add 853 (c71 s h eq) (add 859 (c73 s h eq) (add 988 (c95 s h eq) (add 991 (c97 s h eq) (add 994 (c98 s h eq) (add 997 (c99 s h eq) (add 1000 (c100 s h eq) (add 874 (c74 s h eq) (add 880 (c75 s h eq) (add 1012 (c102 s h eq) (add 1015 (c104 s h eq) (add 1018 (c105 s h eq) (add 895 (c76 s h eq) (add 696 (c619 s h eq) (add 678 (c265 s h eq) (add 513 (c261 s h eq) (add 417 (c535 s h eq) (add 474 (c627 s h eq) (add 429 (c536 s h eq) (add 462 (c538 s h eq) (add 501 (c611 s h eq) (add 459 (c620 s h eq) (add 648 (c617 s h eq) (add 405 (c580 s h eq) (add 465 (c539 s h eq) (add 507 (c612 s h eq) (add 489 (c258 s h eq) (add 510 (c260 s h eq) (add 426 (c581 s h eq) (add 450 (c537 s h eq) (add 468 (c621 s h eq) (add 594 (c0 s h) (add 790 (c652 s h eq) (add 843 (c328 s h eq) (add 892 (c263 s h eq) (add 898 (c267 s h eq) (add 862 (c648 s h eq) (add 838 (c647 s h eq) (add 1021 (c595 s h eq) (add 826 (c533 s h eq) (add 808 (c532 s h eq) (add 939 (c527 s h eq) (add 855 (c526 s h eq) (add 849 (c525 s h eq) (add 831 (c524 s h eq) (add 801 (c540 s h eq) (add 802 (c632 s h eq) (add 814 (c633 s h eq) (add 847 (c635 s h eq) (add 850 (c636 s h eq) (add 916 (c638 s h eq) (add 940 (c639 s h eq) (add 1032 (c663 s h eq) (add 891 (c3 s h) (add 1060 (c402 s h eq) (add 844 (c634 s h eq) (add 856 (c637 s h eq) (add 1033 (c640 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c899 : Cut (present s) (2^463 ||| 2^512 ||| 2^1034) 0 := propagate (add 630 (c49 s h eq) (add 2037 (c175 s h eq) (add 498 (c14 s h eq) (add 495 (c13 s h eq) (add 618 (c48 s h eq) (add 612 (c47 s h eq) (add 609 (c46 s h eq) (add 606 (c43 s h eq) (add 603 (c42 s h eq) (add 726 (c61 s h eq) (add 720 (c60 s h eq) (add 585 (c41 s h eq) (add 708 (c59 s h eq) (add 705 (c58 s h eq) (add 702 (c55 s h eq) (add 699 (c54 s h eq) (add 570 (c40 s h eq) (add 441 (c12 s h eq) (add 564 (c39 s h eq) (add 561 (c38 s h eq) (add 558 (c35 s h eq) (add 684 (c53 s h eq) (add 555 (c841 s h eq) (add 681 (c52 s h eq) (add 552 (c32 s h eq) (add 423 (c11 s h eq) (add 1965 (c174 s h eq) (add 675 (c51 s h eq) (add 546 (c31 s h eq) (add 540 (c30 s h eq) (add 537 (c29 s h eq) (add 534 (c26 s h eq) (add 531 (c25 s h eq) (add 654 (c50 s h eq) (add 525 (c24 s h eq) (add 522 (c21 s h eq) (add 519 (c20 s h eq) (add 516 (c17 s h eq) (add 1035 (c106 s h eq) (add 915 (c79 s h eq) (add 807 (c62 s h eq) (add 936 (c85 s h eq) (add 1323 (c118 s h eq) (add 825 (c65 s h eq) (add 846 (c68 s h eq) (add 1233 (c116 s h eq) (add 852 (c70 s h eq) (add 1011 (c101 s h eq) (add 987 (c94 s h eq) (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1036 (c107 s h eq) (add 1039 (c109 s h eq) (add 1042 (c110 s h eq) (add 1045 (c111 s h eq) (add 919 (c81 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 832 (c890 s h eq) (add 937 (c86 s h eq) (add 2350 (c178 s h eq) (add 811 (c64 s h eq) (add 1327 (c119 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 1282 (c117 s h eq) (add 952 (c91 s h eq) (add 1081 (c112 s h eq) (add 1084 (c113 s h eq) (add 835 (c67 s h eq) (add 2374 (c179 s h eq) (add 970 (c92 s h eq) (add 976 (c93 s h eq) (add 1105 (c114 s h eq) (add 1108 (c115 s h eq) (add 853 (c71 s h eq) (add 859 (c73 s h eq) (add 988 (c95 s h eq) (add 991 (c97 s h eq) (add 994 (c98 s h eq) (add 997 (c99 s h eq) (add 1000 (c100 s h eq) (add 874 (c74 s h eq) (add 880 (c75 s h eq) (add 1012 (c102 s h eq) (add 1015 (c104 s h eq) (add 1018 (c105 s h eq) (add 895 (c76 s h eq) (add 696 (c619 s h eq) (add 678 (c265 s h eq) (add 513 (c261 s h eq) (add 417 (c535 s h eq) (add 474 (c627 s h eq) (add 429 (c536 s h eq) (add 462 (c538 s h eq) (add 501 (c611 s h eq) (add 459 (c620 s h eq) (add 648 (c617 s h eq) (add 405 (c580 s h eq) (add 465 (c539 s h eq) (add 507 (c612 s h eq) (add 489 (c258 s h eq) (add 510 (c260 s h eq) (add 426 (c581 s h eq) (add 450 (c537 s h eq) (add 468 (c621 s h eq) (add 594 (c0 s h) (add 790 (c652 s h eq) (add 843 (c328 s h eq) (add 892 (c263 s h eq) (add 898 (c267 s h eq) (add 862 (c648 s h eq) (add 838 (c647 s h eq) (add 1021 (c595 s h eq) (add 826 (c533 s h eq) (add 808 (c532 s h eq) (add 939 (c527 s h eq) (add 855 (c526 s h eq) (add 849 (c525 s h eq) (add 831 (c524 s h eq) (add 801 (c332 s h eq) (add 1032 (c333 s h eq) (add 802 (c334 s h eq) (add 814 (c335 s h eq) (add 847 (c338 s h eq) (add 916 (c339 s h eq) (add 1033 (c340 s h eq) (add 1060 (c341 s h eq) (add 850 (c480 s h eq) (add 891 (c3 s h) (add 940 (c401 s h eq) (add 844 (c661 s h eq) (add 856 (c662 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c900 : Cut (present s) (2^1032) (2^1746) := propagate (add 1599 (c665 s h eq) (add 0 (c850 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c901 : Cut (present s) (2^463 ||| 2^512) 0 := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 555 (c841 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 1037 (c108 s h eq) (add 917 (c80 s h eq) (add 809 (c63 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c69 s h eq) (add 2387 (c180 s h eq) (add 854 (c72 s h eq) (add 2393 (c181 s h eq) (add 1013 (c103 s h eq) (add 989 (c96 s h eq) (add 1035 (c106 s h eq) (add 915 (c79 s h eq) (add 807 (c62 s h eq) (add 936 (c85 s h eq) (add 1323 (c118 s h eq) (add 825 (c65 s h eq) (add 846 (c68 s h eq) (add 1233 (c116 s h eq) (add 852 (c70 s h eq) (add 1011 (c101 s h eq) (add 987 (c94 s h eq) (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1036 (c107 s h eq) (add 1039 (c109 s h eq) (add 1042 (c110 s h eq) (add 1045 (c111 s h eq) (add 919 (c81 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 832 (c890 s h eq) (add 937 (c86 s h eq) (add 2350 (c178 s h eq) (add 811 (c64 s h eq) (add 1327 (c119 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 1282 (c117 s h eq) (add 952 (c91 s h eq) (add 1081 (c112 s h eq) (add 1084 (c113 s h eq) (add 835 (c67 s h eq) (add 2374 (c179 s h eq) (add 970 (c92 s h eq) (add 976 (c93 s h eq) (add 1105 (c114 s h eq) (add 1108 (c115 s h eq) (add 853 (c71 s h eq) (add 859 (c73 s h eq) (add 988 (c95 s h eq) (add 991 (c97 s h eq) (add 994 (c98 s h eq) (add 997 (c99 s h eq) (add 1000 (c100 s h eq) (add 874 (c74 s h eq) (add 880 (c75 s h eq) (add 1012 (c102 s h eq) (add 1015 (c104 s h eq) (add 1018 (c105 s h eq) (add 895 (c76 s h eq) (add 831 (c524 s h eq) (add 1746 (c806 s h eq) (add 1032 (c900 s h eq) (add 862 (c648 s h eq) (add 838 (c647 s h eq) (add 474 (c627 s h eq) (add 696 (c619 s h eq) (add 648 (c617 s h eq) (add 507 (c612 s h eq) (add 501 (c611 s h eq) (add 1021 (c595 s h eq) (add 465 (c539 s h eq) (add 462 (c538 s h eq) (add 450 (c537 s h eq) (add 429 (c536 s h eq) (add 417 (c535 s h eq) (add 826 (c533 s h eq) (add 808 (c532 s h eq) (add 941 (c531 s h eq) (add 857 (c530 s h eq) (add 851 (c529 s h eq) (add 833 (c528 s h eq) (add 939 (c527 s h eq) (add 855 (c526 s h eq) (add 849 (c525 s h eq) (add 489 (c258 s h eq) (add 510 (c260 s h eq) (add 513 (c261 s h eq) (add 678 (c265 s h eq) (add 898 (c267 s h eq) (add 468 (c621 s h eq) (add 405 (c580 s h eq) (add 426 (c581 s h eq) (add 459 (c620 s h eq) (add 594 (c0 s h) (add 892 (c263 s h eq) (add 843 (c328 s h eq) (add 845 (c432 s h eq) (add 790 (c652 s h eq) (add 803 (c898 s h eq) (add 1034 (c899 s h eq) (add 893 (c5 s h) (add 847 (c406 s h eq) (add 850 (c407 s h eq) (add 916 (c410 s h eq) (add 940 (c411 s h eq) (add 1060 (c412 s h eq) (add 891 (c416 s h eq) (add 801 (c3 s h) (add 802 (c541 s h eq) (add 814 (c542 s h eq) (add 844 (c593 s h eq) (add 856 (c594 s h eq) (add 1033 (c596 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c902 : Cut (present s) 0 (2^697 ||| 2^679 ||| 2^427) := propagate (add 518 (c19 s h eq) (add 2060 (c177 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 419 (c10 s h eq) (add 554 (c34 s h eq) (add 560 (c37 s h eq) (add 704 (c57 s h eq) (add 2051 (c176 s h eq) (add 608 (c45 s h eq) (add 500 (c16 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 555 (c841 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 464 (c829 s h eq) (add 463 (c894 s h eq) (add 509 (c522 s h eq) (add 698 (c523 s h eq) (add 417 (c535 s h eq) (add 429 (c536 s h eq) (add 450 (c537 s h eq) (add 462 (c538 s h eq) (add 465 (c539 s h eq) (add 501 (c611 s h eq) (add 507 (c612 s h eq) (add 648 (c617 s h eq) (add 696 (c619 s h eq) (add 474 (c627 s h eq) (add 428 (c895 s h eq) (add 680 (c896 s h eq) (add 515 (c897 s h eq) (add 512 (c901 s h eq) (add 491 (c2 s h) (add 510 (c434 s h eq) (add 405 (c564 s h eq) (add 426 (c566 s h eq) (add 459 (c568 s h eq) (add 468 (c570 s h eq) (add 489 (c572 s h eq) (add 513 (c574 s h eq) (add 594 (c576 s h eq) (add 678 (c578 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c903 : Cut (present s) (2^679) 0 := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 555 (c841 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 720 (c60 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 630 (c49 s h eq) (add 1035 (c106 s h eq) (add 915 (c79 s h eq) (add 807 (c62 s h eq) (add 936 (c85 s h eq) (add 1323 (c118 s h eq) (add 825 (c65 s h eq) (add 846 (c68 s h eq) (add 1233 (c116 s h eq) (add 852 (c70 s h eq) (add 1011 (c101 s h eq) (add 987 (c94 s h eq) (add 1037 (c108 s h eq) (add 917 (c80 s h eq) (add 809 (c63 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c69 s h eq) (add 2387 (c180 s h eq) (add 854 (c72 s h eq) (add 2393 (c181 s h eq) (add 1013 (c103 s h eq) (add 989 (c96 s h eq) (add 428 (c750 s h eq) (add 509 (c752 s h eq) (add 680 (c755 s h eq) (add 405 (c757 s h eq) (add 417 (c758 s h eq) (add 426 (c759 s h eq) (add 429 (c760 s h eq) (add 468 (c765 s h eq) (add 489 (c766 s h eq) (add 510 (c767 s h eq) (add 513 (c768 s h eq) (add 594 (c769 s h eq) (add 678 (c770 s h eq) (add 464 (c842 s h eq) (add 831 (c237 s h eq) (add 849 (c279 s h eq) (add 855 (c280 s h eq) (add 939 (c281 s h eq) (add 833 (c283 s h eq) (add 851 (c284 s h eq) (add 857 (c285 s h eq) (add 450 (c289 s h eq) (add 462 (c291 s h eq) (add 465 (c292 s h eq) (add 474 (c293 s h eq) (add 501 (c294 s h eq) (add 507 (c295 s h eq) (add 648 (c299 s h eq) (add 696 (c301 s h eq) (add 941 (c417 s h eq) (add 1746 (c806 s h eq) (add 891 (c817 s h eq) (add 459 (c0 s h) (add 1032 (c900 s h eq) (add 1034 (c337 s h eq) (add 893 (c413 s h eq) (add 801 (c557 s h eq) (add 803 (c644 s h eq) (add 843 (c3 s h) (add 845 (c5 s h) (add 0 (c322 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c904 : Cut (present s) (2^697) 0 := propagate (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1594 (c125 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1558 (c798 s h eq) (add 1570 (c799 s h eq) (add 1582 (c800 s h eq) (add 1600 (c801 s h eq) (add 1606 (c802 s h eq) (add 1642 (c803 s h eq) (add 1654 (c804 s h eq) (add 1747 (c805 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c905 : Cut (present s) 0 (2^427) := propagate (add 697 (c904 s h eq) (add 679 (c903 s h eq) (add 0 (c902 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c906 : Cut (present s) (2^428) 0 := propagate (add 427 (c905 s h eq) (add 0 (c182 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c907 : Cut (present s) (2^491) 0 := propagate (add 427 (c905 s h eq) (add 0 (c183 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c908 : Cut (present s) (2^680) 0 := propagate (add 427 (c905 s h eq) (add 0 (c184 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c909 : Cut (present s) (2^1581) 0 := propagate (add 427 (c905 s h eq) (add 0 (c185 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c910 : Cut (present s) (2^1599) 0 := propagate (add 427 (c905 s h eq) (add 0 (c186 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c911 : Cut (present s) (2^1605) 0 := propagate (add 427 (c905 s h eq) (add 0 (c187 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c912 : Cut (present s) (2^1653) 0 := propagate (add 427 (c905 s h eq) (add 0 (c188 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c913 : Cut (present s) (2^1582) 0 := propagate (add 427 (c905 s h eq) (add 0 (c189 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c914 : Cut (present s) (2^1600) 0 := propagate (add 427 (c905 s h eq) (add 0 (c190 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c915 : Cut (present s) (2^1606) 0 := propagate (add 427 (c905 s h eq) (add 0 (c191 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c916 : Cut (present s) (2^1654) 0 := propagate (add 427 (c905 s h eq) (add 0 (c192 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c917 : Cut (present s) (2^808) 0 := propagate (add 427 (c905 s h eq) (add 0 (c193 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c918 : Cut (present s) (2^814) 0 := propagate (add 427 (c905 s h eq) (add 0 (c194 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c919 : Cut (present s) (2^826) 0 := propagate (add 427 (c905 s h eq) (add 0 (c195 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c920 : Cut (present s) (2^1577) 0 := propagate (add 427 (c905 s h eq) (add 0 (c196 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c921 : Cut (present s) (2^1580) 0 := propagate (add 427 (c905 s h eq) (add 0 (c197 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c922 : Cut (present s) (2^1583) 0 := propagate (add 427 (c905 s h eq) (add 0 (c198 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c923 : Cut (present s) (2^417) 0 := propagate (add 427 (c905 s h eq) (add 0 (c199 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c924 : Cut (present s) (2^426) 0 := propagate (add 427 (c905 s h eq) (add 0 (c200 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c925 : Cut (present s) (2^429) 0 := propagate (add 427 (c905 s h eq) (add 0 (c201 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c926 : Cut (present s) (2^856) 0 := propagate (add 427 (c905 s h eq) (add 0 (c204 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c927 : Cut (present s) (2^862) 0 := propagate (add 427 (c905 s h eq) (add 0 (c205 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c928 : Cut (present s) (2^940) 0 := propagate (add 427 (c905 s h eq) (add 0 (c244 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c929 : Cut (present s) (2^468) 0 := propagate (add 427 (c905 s h eq) (add 0 (c248 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c930 : Cut (present s) (2^474) 0 := propagate (add 427 (c905 s h eq) (add 0 (c249 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c931 : Cut (present s) (2^489) 0 := propagate (add 427 (c905 s h eq) (add 0 (c250 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c932 : Cut (present s) (2^594) 0 := propagate (add 427 (c905 s h eq) (add 0 (c298 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c933 : Cut (present s) (2^678) 0 := propagate (add 427 (c905 s h eq) (add 0 (c300 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c934 : Cut (present s) (2^465) 0 := propagate (add 427 (c905 s h eq) (add 0 (c323 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c935 : Cut (present s) (2^1790) 0 := propagate (add 427 (c905 s h eq) (add 0 (c483 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c936 : Cut (present s) (2^464) 0 := propagate (add 427 (c905 s h eq) (add 0 (c830 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c937 : Cut (present s) (2^515 ||| 2^802 ||| 2^1557) 0 := propagate (add 630 (c49 s h eq) (add 594 (c932 s h eq) (add 2037 (c175 s h eq) (add 498 (c14 s h eq) (add 495 (c13 s h eq) (add 618 (c48 s h eq) (add 426 (c924 s h eq) (add 612 (c47 s h eq) (add 609 (c46 s h eq) (add 606 (c43 s h eq) (add 603 (c42 s h eq) (add 726 (c61 s h eq) (add 489 (c931 s h eq) (add 465 (c934 s h eq) (add 720 (c60 s h eq) (add 1233 (c116 s h eq) (add 585 (c41 s h eq) (add 708 (c59 s h eq) (add 705 (c58 s h eq) (add 702 (c55 s h eq) (add 699 (c54 s h eq) (add 570 (c40 s h eq) (add 441 (c12 s h eq) (add 564 (c39 s h eq) (add 561 (c38 s h eq) (add 558 (c35 s h eq) (add 684 (c53 s h eq) (add 555 (c841 s h eq) (add 429 (c925 s h eq) (add 681 (c52 s h eq) (add 552 (c32 s h eq) (add 423 (c11 s h eq) (add 474 (c930 s h eq) (add 1323 (c118 s h eq) (add 1965 (c174 s h eq) (add 675 (c51 s h eq) (add 546 (c31 s h eq) (add 417 (c923 s h eq) (add 540 (c30 s h eq) (add 537 (c29 s h eq) (add 534 (c26 s h eq) (add 531 (c25 s h eq) (add 654 (c50 s h eq) (add 525 (c24 s h eq) (add 522 (c21 s h eq) (add 678 (c933 s h eq) (add 519 (c20 s h eq) (add 516 (c17 s h eq) (add 468 (c929 s h eq) (add 427 (c905 s h eq) (add 1582 (c913 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1606 (c915 s h eq) (add 1594 (c125 s h eq) (add 1654 (c916 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1600 (c914 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 513 (c387 s h eq) (add 462 (c381 s h eq) (add 501 (c384 s h eq) (add 450 (c379 s h eq) (add 648 (c390 s h eq) (add 405 (c376 s h eq) (add 507 (c385 s h eq) (add 510 (c386 s h eq) (add 459 (c380 s h eq) (add 696 (c0 s h) (add 1642 (c391 s h eq) (add 1570 (c302 s h eq) (add 1558 (c202 s h eq) (add 1747 (c442 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c938 : Cut (present s) (2^515 ||| 2^838 ||| 2^1557) 0 := propagate (add 630 (c49 s h eq) (add 594 (c932 s h eq) (add 2037 (c175 s h eq) (add 498 (c14 s h eq) (add 495 (c13 s h eq) (add 618 (c48 s h eq) (add 426 (c924 s h eq) (add 612 (c47 s h eq) (add 609 (c46 s h eq) (add 606 (c43 s h eq) (add 603 (c42 s h eq) (add 726 (c61 s h eq) (add 489 (c931 s h eq) (add 465 (c934 s h eq) (add 720 (c60 s h eq) (add 1233 (c116 s h eq) (add 585 (c41 s h eq) (add 708 (c59 s h eq) (add 705 (c58 s h eq) (add 702 (c55 s h eq) (add 699 (c54 s h eq) (add 570 (c40 s h eq) (add 441 (c12 s h eq) (add 564 (c39 s h eq) (add 561 (c38 s h eq) (add 558 (c35 s h eq) (add 684 (c53 s h eq) (add 555 (c841 s h eq) (add 429 (c925 s h eq) (add 681 (c52 s h eq) (add 552 (c32 s h eq) (add 423 (c11 s h eq) (add 474 (c930 s h eq) (add 1323 (c118 s h eq) (add 1965 (c174 s h eq) (add 675 (c51 s h eq) (add 546 (c31 s h eq) (add 417 (c923 s h eq) (add 540 (c30 s h eq) (add 537 (c29 s h eq) (add 534 (c26 s h eq) (add 531 (c25 s h eq) (add 654 (c50 s h eq) (add 525 (c24 s h eq) (add 522 (c21 s h eq) (add 678 (c933 s h eq) (add 519 (c20 s h eq) (add 516 (c17 s h eq) (add 468 (c929 s h eq) (add 427 (c905 s h eq) (add 1582 (c913 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1606 (c915 s h eq) (add 1594 (c125 s h eq) (add 1654 (c916 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1600 (c914 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 513 (c387 s h eq) (add 462 (c381 s h eq) (add 501 (c384 s h eq) (add 450 (c379 s h eq) (add 648 (c390 s h eq) (add 405 (c376 s h eq) (add 507 (c385 s h eq) (add 510 (c386 s h eq) (add 459 (c380 s h eq) (add 696 (c0 s h) (add 1642 (c391 s h eq) (add 1570 (c302 s h eq) (add 1747 (c443 s h eq) (add 1558 (c203 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c939 : Cut (present s) (2^515 ||| 2^1557 ||| 2^1747) (2^1649 ||| 2^1625 ||| 2^1613 ||| 2^1595) := propagate (add 1664 (c138 s h eq) (add 1796 (c169 s h eq) (add 1670 (c139 s h eq) (add 1673 (c140 s h eq) (add 2060 (c177 s h eq) (add 1676 (c141 s h eq) (add 1679 (c142 s h eq) (add 1685 (c143 s h eq) (add 1688 (c144 s h eq) (add 1691 (c145 s h eq) (add 1694 (c146 s h eq) (add 1697 (c147 s h eq) (add 1580 (c921 s h eq) (add 1700 (c148 s h eq) (add 1829 (c832 s h eq) (add 1703 (c149 s h eq) (add 1832 (c170 s h eq) (add 1835 (c171 s h eq) (add 1838 (c172 s h eq) (add 1841 (c173 s h eq) (add 1790 (c935 s h eq) (add 1604 (c128 s h eq) (add 1739 (c152 s h eq) (add 2387 (c180 s h eq) (add 1616 (c129 s h eq) (add 1745 (c155 s h eq) (add 2051 (c176 s h eq) (add 1622 (c130 s h eq) (add 1751 (c158 s h eq) (add 2393 (c181 s h eq) (add 1583 (c922 s h eq) (add 1628 (c131 s h eq) (add 1757 (c159 s h eq) (add 1577 (c920 s h eq) (add 1760 (c160 s h eq) (add 1763 (c161 s h eq) (add 1766 (c162 s h eq) (add 1769 (c163 s h eq) (add 1772 (c164 s h eq) (add 1775 (c165 s h eq) (add 1652 (c136 s h eq) (add 1781 (c166 s h eq) (add 1787 (c168 s h eq) (add 1784 (c167 s h eq) (add 1661 (c137 s h eq) (add 1667 (c654 s h eq) (add 1643 (c650 s h eq) (add 1571 (c624 s h eq) (add 1601 (c447 s h eq) (add 1619 (c449 s h eq) (add 1631 (c451 s h eq) (add 1748 (c454 s h eq) (add 1559 (c444 s h eq) (add 1607 (c448 s h eq) (add 1655 (c453 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c940 : Cut (present s) (2^515 ||| 2^1557) (2^1649 ||| 2^1625 ||| 2^1613 ||| 2^1595) := propagate (add 630 (c49 s h eq) (add 594 (c932 s h eq) (add 2037 (c175 s h eq) (add 498 (c14 s h eq) (add 495 (c13 s h eq) (add 618 (c48 s h eq) (add 426 (c924 s h eq) (add 612 (c47 s h eq) (add 609 (c46 s h eq) (add 606 (c43 s h eq) (add 603 (c42 s h eq) (add 726 (c61 s h eq) (add 489 (c931 s h eq) (add 465 (c934 s h eq) (add 720 (c60 s h eq) (add 1233 (c116 s h eq) (add 585 (c41 s h eq) (add 708 (c59 s h eq) (add 705 (c58 s h eq) (add 702 (c55 s h eq) (add 699 (c54 s h eq) (add 570 (c40 s h eq) (add 441 (c12 s h eq) (add 564 (c39 s h eq) (add 561 (c38 s h eq) (add 558 (c35 s h eq) (add 427 (c905 s h eq) (add 684 (c53 s h eq) (add 555 (c841 s h eq) (add 429 (c925 s h eq) (add 681 (c52 s h eq) (add 552 (c32 s h eq) (add 423 (c11 s h eq) (add 474 (c930 s h eq) (add 1323 (c118 s h eq) (add 1965 (c174 s h eq) (add 675 (c51 s h eq) (add 546 (c31 s h eq) (add 417 (c923 s h eq) (add 540 (c30 s h eq) (add 537 (c29 s h eq) (add 534 (c26 s h eq) (add 531 (c25 s h eq) (add 654 (c50 s h eq) (add 525 (c24 s h eq) (add 522 (c21 s h eq) (add 678 (c933 s h eq) (add 519 (c20 s h eq) (add 516 (c17 s h eq) (add 468 (c929 s h eq) (add 1582 (c913 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1606 (c915 s h eq) (add 1594 (c125 s h eq) (add 1654 (c916 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1600 (c914 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1664 (c138 s h eq) (add 1796 (c169 s h eq) (add 1670 (c139 s h eq) (add 1673 (c140 s h eq) (add 2060 (c177 s h eq) (add 1676 (c141 s h eq) (add 1679 (c142 s h eq) (add 1685 (c143 s h eq) (add 1688 (c144 s h eq) (add 1691 (c145 s h eq) (add 1694 (c146 s h eq) (add 1697 (c147 s h eq) (add 1580 (c921 s h eq) (add 1700 (c148 s h eq) (add 1829 (c832 s h eq) (add 1703 (c149 s h eq) (add 1832 (c170 s h eq) (add 1835 (c171 s h eq) (add 1838 (c172 s h eq) (add 1841 (c173 s h eq) (add 1790 (c935 s h eq) (add 1604 (c128 s h eq) (add 1739 (c152 s h eq) (add 2387 (c180 s h eq) (add 1616 (c129 s h eq) (add 1745 (c155 s h eq) (add 2051 (c176 s h eq) (add 1622 (c130 s h eq) (add 1751 (c158 s h eq) (add 2393 (c181 s h eq) (add 1583 (c922 s h eq) (add 1628 (c131 s h eq) (add 1757 (c159 s h eq) (add 1577 (c920 s h eq) (add 1760 (c160 s h eq) (add 1763 (c161 s h eq) (add 1766 (c162 s h eq) (add 1769 (c163 s h eq) (add 1772 (c164 s h eq) (add 1775 (c165 s h eq) (add 1652 (c136 s h eq) (add 1781 (c166 s h eq) (add 1787 (c168 s h eq) (add 1784 (c167 s h eq) (add 1661 (c137 s h eq) (add 513 (c387 s h eq) (add 462 (c381 s h eq) (add 501 (c384 s h eq) (add 450 (c379 s h eq) (add 648 (c390 s h eq) (add 405 (c376 s h eq) (add 507 (c385 s h eq) (add 510 (c386 s h eq) (add 459 (c380 s h eq) (add 696 (c0 s h) (add 1642 (c391 s h eq) (add 1570 (c302 s h eq) (add 1667 (c654 s h eq) (add 1643 (c650 s h eq) (add 1571 (c624 s h eq) (add 1747 (c939 s h eq) (add 1558 (c7 s h) (add 1607 (c211 s h eq) (add 1619 (c212 s h eq) (add 1631 (c214 s h eq) (add 1601 (c210 s h eq) (add 1655 (c217 s h eq) (add 1748 (c219 s h eq) (add 1559 (c206 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c941 : Cut (present s) (2^515 ||| 2^1557 ||| 2^1595) 0 := propagate (add 630 (c49 s h eq) (add 594 (c932 s h eq) (add 2037 (c175 s h eq) (add 498 (c14 s h eq) (add 495 (c13 s h eq) (add 618 (c48 s h eq) (add 426 (c924 s h eq) (add 612 (c47 s h eq) (add 609 (c46 s h eq) (add 606 (c43 s h eq) (add 603 (c42 s h eq) (add 726 (c61 s h eq) (add 489 (c931 s h eq) (add 465 (c934 s h eq) (add 720 (c60 s h eq) (add 1233 (c116 s h eq) (add 585 (c41 s h eq) (add 708 (c59 s h eq) (add 705 (c58 s h eq) (add 702 (c55 s h eq) (add 699 (c54 s h eq) (add 570 (c40 s h eq) (add 441 (c12 s h eq) (add 564 (c39 s h eq) (add 561 (c38 s h eq) (add 558 (c35 s h eq) (add 427 (c905 s h eq) (add 684 (c53 s h eq) (add 555 (c841 s h eq) (add 429 (c925 s h eq) (add 681 (c52 s h eq) (add 552 (c32 s h eq) (add 423 (c11 s h eq) (add 474 (c930 s h eq) (add 1323 (c118 s h eq) (add 1965 (c174 s h eq) (add 675 (c51 s h eq) (add 546 (c31 s h eq) (add 417 (c923 s h eq) (add 540 (c30 s h eq) (add 537 (c29 s h eq) (add 534 (c26 s h eq) (add 531 (c25 s h eq) (add 654 (c50 s h eq) (add 525 (c24 s h eq) (add 522 (c21 s h eq) (add 678 (c933 s h eq) (add 519 (c20 s h eq) (add 516 (c17 s h eq) (add 468 (c929 s h eq) (add 1582 (c913 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1606 (c915 s h eq) (add 1594 (c125 s h eq) (add 1654 (c916 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1600 (c914 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 513 (c387 s h eq) (add 462 (c381 s h eq) (add 501 (c384 s h eq) (add 450 (c379 s h eq) (add 648 (c390 s h eq) (add 405 (c376 s h eq) (add 507 (c385 s h eq) (add 510 (c386 s h eq) (add 459 (c380 s h eq) (add 696 (c0 s h) (add 1642 (c391 s h eq) (add 1570 (c302 s h eq) (add 1558 (c209 s h eq) (add 1747 (c446 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c942 : Cut (present s) (2^515 ||| 2^843 ||| 2^1613) 0 := propagate (add 1650 (c134 s h eq) (add 1647 (c132 s h eq) (add 1749 (c156 s h eq) (add 630 (c49 s h eq) (add 594 (c932 s h eq) (add 2037 (c175 s h eq) (add 498 (c14 s h eq) (add 495 (c13 s h eq) (add 618 (c48 s h eq) (add 426 (c924 s h eq) (add 612 (c47 s h eq) (add 609 (c46 s h eq) (add 606 (c43 s h eq) (add 603 (c42 s h eq) (add 726 (c61 s h eq) (add 489 (c931 s h eq) (add 465 (c934 s h eq) (add 720 (c60 s h eq) (add 1233 (c116 s h eq) (add 585 (c41 s h eq) (add 708 (c59 s h eq) (add 705 (c58 s h eq) (add 702 (c55 s h eq) (add 699 (c54 s h eq) (add 570 (c40 s h eq) (add 441 (c12 s h eq) (add 564 (c39 s h eq) (add 561 (c38 s h eq) (add 558 (c35 s h eq) (add 684 (c53 s h eq) (add 555 (c841 s h eq) (add 429 (c925 s h eq) (add 681 (c52 s h eq) (add 552 (c32 s h eq) (add 423 (c11 s h eq) (add 474 (c930 s h eq) (add 1323 (c118 s h eq) (add 675 (c51 s h eq) (add 546 (c31 s h eq) (add 417 (c923 s h eq) (add 540 (c30 s h eq) (add 537 (c29 s h eq) (add 534 (c26 s h eq) (add 531 (c25 s h eq) (add 654 (c50 s h eq) (add 525 (c24 s h eq) (add 522 (c21 s h eq) (add 678 (c933 s h eq) (add 519 (c20 s h eq) (add 516 (c17 s h eq) (add 468 (c929 s h eq) (add 1743 (c153 s h eq) (add 1737 (c150 s h eq) (add 1581 (c909 s h eq) (add 1602 (c126 s h eq) (add 1599 (c910 s h eq) (add 1593 (c124 s h eq) (add 1653 (c912 s h eq) (add 1965 (c174 s h eq) (add 1578 (c122 s h eq) (add 1575 (c120 s h eq) (add 1605 (c911 s h eq) (add 427 (c905 s h eq) (add 1037 (c108 s h eq) (add 917 (c80 s h eq) (add 809 (c63 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c69 s h eq) (add 2387 (c180 s h eq) (add 854 (c72 s h eq) (add 2393 (c181 s h eq) (add 1013 (c103 s h eq) (add 989 (c96 s h eq) (add 1569 (c459 s h eq) (add 513 (c387 s h eq) (add 462 (c381 s h eq) (add 501 (c384 s h eq) (add 450 (c379 s h eq) (add 648 (c390 s h eq) (add 405 (c376 s h eq) (add 507 (c385 s h eq) (add 510 (c386 s h eq) (add 459 (c380 s h eq) (add 696 (c0 s h) (add 1641 (c501 s h eq) (add 1746 (c515 s h eq) (add 1557 (c6 s h) (add 941 (c418 s h eq) (add 851 (c430 s h eq) (add 803 (c623 s h eq) (add 893 (c403 s h eq) (add 833 (c228 s h eq) (add 857 (c230 s h eq) (add 1034 (c233 s h eq) (add 845 (c236 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c943 : Cut (present s) (2^515 ||| 2^1557 ||| 2^1625) 0 := propagate (add 630 (c49 s h eq) (add 594 (c932 s h eq) (add 2037 (c175 s h eq) (add 498 (c14 s h eq) (add 495 (c13 s h eq) (add 618 (c48 s h eq) (add 426 (c924 s h eq) (add 612 (c47 s h eq) (add 609 (c46 s h eq) (add 606 (c43 s h eq) (add 603 (c42 s h eq) (add 726 (c61 s h eq) (add 489 (c931 s h eq) (add 465 (c934 s h eq) (add 720 (c60 s h eq) (add 1233 (c116 s h eq) (add 585 (c41 s h eq) (add 708 (c59 s h eq) (add 705 (c58 s h eq) (add 702 (c55 s h eq) (add 699 (c54 s h eq) (add 570 (c40 s h eq) (add 441 (c12 s h eq) (add 564 (c39 s h eq) (add 561 (c38 s h eq) (add 558 (c35 s h eq) (add 427 (c905 s h eq) (add 684 (c53 s h eq) (add 555 (c841 s h eq) (add 429 (c925 s h eq) (add 681 (c52 s h eq) (add 552 (c32 s h eq) (add 423 (c11 s h eq) (add 474 (c930 s h eq) (add 1323 (c118 s h eq) (add 1965 (c174 s h eq) (add 675 (c51 s h eq) (add 546 (c31 s h eq) (add 417 (c923 s h eq) (add 540 (c30 s h eq) (add 537 (c29 s h eq) (add 534 (c26 s h eq) (add 531 (c25 s h eq) (add 654 (c50 s h eq) (add 525 (c24 s h eq) (add 522 (c21 s h eq) (add 678 (c933 s h eq) (add 519 (c20 s h eq) (add 516 (c17 s h eq) (add 468 (c929 s h eq) (add 1582 (c913 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1606 (c915 s h eq) (add 1594 (c125 s h eq) (add 1654 (c916 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1600 (c914 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 513 (c387 s h eq) (add 462 (c381 s h eq) (add 501 (c384 s h eq) (add 450 (c379 s h eq) (add 648 (c390 s h eq) (add 405 (c376 s h eq) (add 507 (c385 s h eq) (add 510 (c386 s h eq) (add 459 (c380 s h eq) (add 696 (c0 s h) (add 1642 (c391 s h eq) (add 1570 (c302 s h eq) (add 1558 (c213 s h eq) (add 1747 (c450 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c944 : Cut (present s) (2^515 ||| 2^843) 0 := propagate (add 630 (c49 s h eq) (add 594 (c932 s h eq) (add 498 (c14 s h eq) (add 495 (c13 s h eq) (add 618 (c48 s h eq) (add 426 (c924 s h eq) (add 612 (c47 s h eq) (add 609 (c46 s h eq) (add 606 (c43 s h eq) (add 603 (c42 s h eq) (add 726 (c61 s h eq) (add 489 (c931 s h eq) (add 465 (c934 s h eq) (add 720 (c60 s h eq) (add 1233 (c116 s h eq) (add 585 (c41 s h eq) (add 708 (c59 s h eq) (add 705 (c58 s h eq) (add 702 (c55 s h eq) (add 699 (c54 s h eq) (add 570 (c40 s h eq) (add 441 (c12 s h eq) (add 564 (c39 s h eq) (add 561 (c38 s h eq) (add 558 (c35 s h eq) (add 427 (c905 s h eq) (add 684 (c53 s h eq) (add 555 (c841 s h eq) (add 429 (c925 s h eq) (add 681 (c52 s h eq) (add 552 (c32 s h eq) (add 423 (c11 s h eq) (add 474 (c930 s h eq) (add 1323 (c118 s h eq) (add 675 (c51 s h eq) (add 546 (c31 s h eq) (add 417 (c923 s h eq) (add 540 (c30 s h eq) (add 537 (c29 s h eq) (add 534 (c26 s h eq) (add 531 (c25 s h eq) (add 654 (c50 s h eq) (add 525 (c24 s h eq) (add 522 (c21 s h eq) (add 678 (c933 s h eq) (add 519 (c20 s h eq) (add 516 (c17 s h eq) (add 468 (c929 s h eq) (add 1605 (c911 s h eq) (add 1575 (c120 s h eq) (add 1578 (c122 s h eq) (add 1965 (c174 s h eq) (add 1653 (c912 s h eq) (add 1593 (c124 s h eq) (add 1599 (c910 s h eq) (add 1602 (c126 s h eq) (add 1581 (c909 s h eq) (add 1737 (c150 s h eq) (add 1743 (c153 s h eq) (add 1749 (c156 s h eq) (add 2037 (c175 s h eq) (add 1647 (c132 s h eq) (add 1650 (c134 s h eq) (add 1582 (c913 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1606 (c915 s h eq) (add 1594 (c125 s h eq) (add 1654 (c916 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1600 (c914 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 513 (c387 s h eq) (add 462 (c381 s h eq) (add 501 (c384 s h eq) (add 450 (c379 s h eq) (add 648 (c390 s h eq) (add 405 (c376 s h eq) (add 507 (c385 s h eq) (add 510 (c386 s h eq) (add 459 (c380 s h eq) (add 696 (c0 s h) (add 1641 (c501 s h eq) (add 1642 (c391 s h eq) (add 1569 (c459 s h eq) (add 1570 (c302 s h eq) (add 1746 (c515 s h eq) (add 1557 (c6 s h) (add 1595 (c941 s h eq) (add 1613 (c942 s h eq) (add 1625 (c943 s h eq) (add 1649 (c940 s h eq) (add 1558 (c216 s h eq) (add 1747 (c452 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c945 : Cut (present s) (2^515 ||| 2^1557 ||| 2^1649) 0 := propagate (add 630 (c49 s h eq) (add 594 (c932 s h eq) (add 2037 (c175 s h eq) (add 498 (c14 s h eq) (add 495 (c13 s h eq) (add 618 (c48 s h eq) (add 426 (c924 s h eq) (add 612 (c47 s h eq) (add 609 (c46 s h eq) (add 606 (c43 s h eq) (add 603 (c42 s h eq) (add 726 (c61 s h eq) (add 489 (c931 s h eq) (add 465 (c934 s h eq) (add 720 (c60 s h eq) (add 1233 (c116 s h eq) (add 585 (c41 s h eq) (add 708 (c59 s h eq) (add 705 (c58 s h eq) (add 702 (c55 s h eq) (add 699 (c54 s h eq) (add 570 (c40 s h eq) (add 441 (c12 s h eq) (add 564 (c39 s h eq) (add 561 (c38 s h eq) (add 558 (c35 s h eq) (add 427 (c905 s h eq) (add 684 (c53 s h eq) (add 555 (c841 s h eq) (add 429 (c925 s h eq) (add 681 (c52 s h eq) (add 552 (c32 s h eq) (add 423 (c11 s h eq) (add 474 (c930 s h eq) (add 1323 (c118 s h eq) (add 1965 (c174 s h eq) (add 675 (c51 s h eq) (add 546 (c31 s h eq) (add 417 (c923 s h eq) (add 540 (c30 s h eq) (add 537 (c29 s h eq) (add 534 (c26 s h eq) (add 531 (c25 s h eq) (add 654 (c50 s h eq) (add 525 (c24 s h eq) (add 522 (c21 s h eq) (add 678 (c933 s h eq) (add 519 (c20 s h eq) (add 516 (c17 s h eq) (add 468 (c929 s h eq) (add 1582 (c913 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1606 (c915 s h eq) (add 1594 (c125 s h eq) (add 1654 (c916 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1600 (c914 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 513 (c387 s h eq) (add 462 (c381 s h eq) (add 501 (c384 s h eq) (add 450 (c379 s h eq) (add 648 (c390 s h eq) (add 405 (c376 s h eq) (add 507 (c385 s h eq) (add 510 (c386 s h eq) (add 459 (c380 s h eq) (add 696 (c0 s h) (add 1642 (c391 s h eq) (add 1570 (c302 s h eq) (add 1558 (c216 s h eq) (add 1747 (c452 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c946 : Cut (present s) (2^515 ||| 2^1557) (2^891 ||| 2^801) := propagate (add 1035 (c106 s h eq) (add 915 (c79 s h eq) (add 807 (c62 s h eq) (add 936 (c85 s h eq) (add 1323 (c118 s h eq) (add 825 (c65 s h eq) (add 846 (c68 s h eq) (add 1233 (c116 s h eq) (add 852 (c70 s h eq) (add 1011 (c101 s h eq) (add 987 (c94 s h eq) (add 1037 (c108 s h eq) (add 917 (c80 s h eq) (add 809 (c63 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c69 s h eq) (add 2387 (c180 s h eq) (add 854 (c72 s h eq) (add 2393 (c181 s h eq) (add 1013 (c103 s h eq) (add 989 (c96 s h eq) (add 901 (c77 s h eq) (add 904 (c78 s h eq) (add 1036 (c107 s h eq) (add 1039 (c109 s h eq) (add 1042 (c110 s h eq) (add 1045 (c111 s h eq) (add 919 (c81 s h eq) (add 922 (c82 s h eq) (add 925 (c83 s h eq) (add 928 (c84 s h eq) (add 808 (c917 s h eq) (add 832 (c890 s h eq) (add 937 (c86 s h eq) (add 2350 (c178 s h eq) (add 811 (c64 s h eq) (add 940 (c928 s h eq) (add 1327 (c119 s h eq) (add 814 (c918 s h eq) (add 943 (c88 s h eq) (add 946 (c89 s h eq) (add 949 (c90 s h eq) (add 1282 (c117 s h eq) (add 952 (c91 s h eq) (add 1081 (c112 s h eq) (add 826 (c919 s h eq) (add 1084 (c113 s h eq) (add 835 (c67 s h eq) (add 2374 (c179 s h eq) (add 970 (c92 s h eq) (add 862 (c927 s h eq) (add 976 (c93 s h eq) (add 1105 (c114 s h eq) (add 856 (c926 s h eq) (add 1108 (c115 s h eq) (add 853 (c71 s h eq) (add 859 (c73 s h eq) (add 988 (c95 s h eq) (add 991 (c97 s h eq) (add 994 (c98 s h eq) (add 997 (c99 s h eq) (add 1000 (c100 s h eq) (add 874 (c74 s h eq) (add 880 (c75 s h eq) (add 1012 (c102 s h eq) (add 1015 (c104 s h eq) (add 1018 (c105 s h eq) (add 895 (c76 s h eq) (add 843 (c944 s h eq) (add 803 (c623 s h eq) (add 893 (c403 s h eq) (add 898 (c268 s h eq) (add 1032 (c305 s h eq) (add 939 (c357 s h eq) (add 802 (c937 s h eq) (add 838 (c938 s h eq) (add 1595 (c941 s h eq) (add 1625 (c943 s h eq) (add 1649 (c945 s h eq) (add 1613 (c940 s h eq) (add 849 (c223 s h eq) (add 855 (c224 s h eq) (add 833 (c228 s h eq) (add 851 (c229 s h eq) (add 857 (c230 s h eq) (add 941 (c232 s h eq) (add 1034 (c233 s h eq) (add 1060 (c247 s h eq) (add 831 (c3 s h) (add 845 (c5 s h) (add 790 (c239 s h eq) (add 844 (c241 s h eq) (add 847 (c242 s h eq) (add 1021 (c245 s h eq) (add 1033 (c246 s h eq) (add 916 (c457 s h eq) (add 850 (c243 s h eq) (add 892 (c252 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c947 : Cut (present s) (2^1746) 0 := propagate (add 831 (c514 s h eq) (add 0 (c806 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c948 : Cut (present s) (2^1032) 0 := propagate (add 1746 (c947 s h eq) (add 0 (c900 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c949 : Cut (present s) (2^515 ||| 2^1557) (2^1649 ||| 2^1625 ||| 2^1595) := propagate (add 1613 (c940 s h eq) (add 801 (c222 s h eq) (add 891 (c225 s h eq) (add 0 (c946 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c950 : Cut (present s) (2^515 ||| 2^1557) 0 := propagate (add 1595 (c941 s h eq) (add 1625 (c943 s h eq) (add 1649 (c945 s h eq) (add 0 (c949 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c951 : Cut (present s) (2^515) 0 := propagate (add 427 (c905 s h eq) (add 468 (c929 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 678 (c933 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 417 (c923 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1323 (c118 s h eq) (add 474 (c930 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 429 (c925 s h eq) (add 555 (c841 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 465 (c934 s h eq) (add 489 (c931 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 426 (c924 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 594 (c932 s h eq) (add 630 (c49 s h eq) (add 1746 (c947 s h eq) (add 1605 (c911 s h eq) (add 1575 (c120 s h eq) (add 1578 (c122 s h eq) (add 1965 (c174 s h eq) (add 1653 (c912 s h eq) (add 1593 (c124 s h eq) (add 1599 (c910 s h eq) (add 1602 (c126 s h eq) (add 1581 (c909 s h eq) (add 1737 (c150 s h eq) (add 1743 (c153 s h eq) (add 1749 (c156 s h eq) (add 2037 (c175 s h eq) (add 1647 (c132 s h eq) (add 1650 (c134 s h eq) (add 405 (c376 s h eq) (add 459 (c380 s h eq) (add 462 (c381 s h eq) (add 501 (c384 s h eq) (add 507 (c385 s h eq) (add 510 (c386 s h eq) (add 513 (c387 s h eq) (add 648 (c390 s h eq) (add 450 (c379 s h eq) (add 1569 (c459 s h eq) (add 696 (c0 s h) (add 1641 (c501 s h eq) (add 1557 (c6 s h) (add 0 (c950 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c952 : Cut (present s) (2^698 ||| 2^1613) (2^939) := propagate (add 1037 (c108 s h eq) (add 917 (c80 s h eq) (add 809 (c63 s h eq) (add 938 (c87 s h eq) (add 827 (c66 s h eq) (add 848 (c69 s h eq) (add 2387 (c180 s h eq) (add 854 (c72 s h eq) (add 2393 (c181 s h eq) (add 1013 (c103 s h eq) (add 989 (c96 s h eq) (add 468 (c929 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 678 (c933 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 417 (c923 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 474 (c930 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 429 (c925 s h eq) (add 555 (c841 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 720 (c60 s h eq) (add 465 (c934 s h eq) (add 489 (c931 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 426 (c924 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 594 (c932 s h eq) (add 630 (c49 s h eq) (add 1035 (c106 s h eq) (add 915 (c79 s h eq) (add 807 (c62 s h eq) (add 936 (c85 s h eq) (add 1323 (c118 s h eq) (add 1032 (c948 s h eq) (add 825 (c65 s h eq) (add 846 (c68 s h eq) (add 1233 (c116 s h eq) (add 852 (c70 s h eq) (add 1011 (c101 s h eq) (add 987 (c94 s h eq) (add 851 (c473 s h eq) (add 696 (c428 s h eq) (add 648 (c427 s h eq) (add 513 (c425 s h eq) (add 510 (c424 s h eq) (add 507 (c423 s h eq) (add 462 (c422 s h eq) (add 459 (c421 s h eq) (add 450 (c420 s h eq) (add 1034 (c331 s h eq) (add 801 (c222 s h eq) (add 849 (c223 s h eq) (add 855 (c224 s h eq) (add 891 (c225 s h eq) (add 803 (c227 s h eq) (add 833 (c228 s h eq) (add 857 (c230 s h eq) (add 893 (c231 s h eq) (add 941 (c232 s h eq) (add 405 (c234 s h eq) (add 845 (c5 s h) (add 501 (c0 s h) (add 843 (c236 s h eq) (add 831 (c251 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c953 : Cut (present s) (2^405 ||| 2^1557) 0 := propagate (add 1582 (c913 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1606 (c915 s h eq) (add 1594 (c125 s h eq) (add 1654 (c916 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1600 (c914 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1570 (c317 s h eq) (add 1642 (c356 s h eq) (add 1747 (c456 s h eq) (add 1558 (c221 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c954 : Cut (present s) (2^1557 ||| 2^1570) (2^1649 ||| 2^1625 ||| 2^1613 ||| 2^1601 ||| 2^1595) := propagate (add 1664 (c138 s h eq) (add 1796 (c169 s h eq) (add 1670 (c139 s h eq) (add 1673 (c140 s h eq) (add 2060 (c177 s h eq) (add 1676 (c141 s h eq) (add 1679 (c142 s h eq) (add 1685 (c143 s h eq) (add 1688 (c144 s h eq) (add 1691 (c145 s h eq) (add 1694 (c146 s h eq) (add 1697 (c147 s h eq) (add 1580 (c921 s h eq) (add 1700 (c148 s h eq) (add 1829 (c832 s h eq) (add 1703 (c149 s h eq) (add 1832 (c170 s h eq) (add 1835 (c171 s h eq) (add 1838 (c172 s h eq) (add 1841 (c173 s h eq) (add 1790 (c935 s h eq) (add 1604 (c128 s h eq) (add 1739 (c152 s h eq) (add 2387 (c180 s h eq) (add 1616 (c129 s h eq) (add 1745 (c155 s h eq) (add 2051 (c176 s h eq) (add 1622 (c130 s h eq) (add 1751 (c158 s h eq) (add 2393 (c181 s h eq) (add 1583 (c922 s h eq) (add 1628 (c131 s h eq) (add 1757 (c159 s h eq) (add 1577 (c920 s h eq) (add 1760 (c160 s h eq) (add 1763 (c161 s h eq) (add 1766 (c162 s h eq) (add 1769 (c163 s h eq) (add 1772 (c164 s h eq) (add 1775 (c165 s h eq) (add 1652 (c136 s h eq) (add 1781 (c166 s h eq) (add 1787 (c168 s h eq) (add 1784 (c167 s h eq) (add 1661 (c137 s h eq) (add 1559 (c306 s h eq) (add 1571 (c307 s h eq) (add 1607 (c309 s h eq) (add 1619 (c310 s h eq) (add 1631 (c311 s h eq) (add 1643 (c312 s h eq) (add 1655 (c314 s h eq) (add 1667 (c315 s h eq) (add 1748 (c316 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c955 : Cut (present s) (2^1557 ||| 2^1642) (2^1649 ||| 2^1625 ||| 2^1613 ||| 2^1601 ||| 2^1595) := propagate (add 1664 (c138 s h eq) (add 1796 (c169 s h eq) (add 1670 (c139 s h eq) (add 1673 (c140 s h eq) (add 2060 (c177 s h eq) (add 1676 (c141 s h eq) (add 1679 (c142 s h eq) (add 1685 (c143 s h eq) (add 1688 (c144 s h eq) (add 1691 (c145 s h eq) (add 1694 (c146 s h eq) (add 1697 (c147 s h eq) (add 1580 (c921 s h eq) (add 1700 (c148 s h eq) (add 1829 (c832 s h eq) (add 1703 (c149 s h eq) (add 1832 (c170 s h eq) (add 1835 (c171 s h eq) (add 1838 (c172 s h eq) (add 1841 (c173 s h eq) (add 1790 (c935 s h eq) (add 1604 (c128 s h eq) (add 1739 (c152 s h eq) (add 2387 (c180 s h eq) (add 1616 (c129 s h eq) (add 1745 (c155 s h eq) (add 2051 (c176 s h eq) (add 1622 (c130 s h eq) (add 1751 (c158 s h eq) (add 2393 (c181 s h eq) (add 1583 (c922 s h eq) (add 1628 (c131 s h eq) (add 1757 (c159 s h eq) (add 1577 (c920 s h eq) (add 1760 (c160 s h eq) (add 1763 (c161 s h eq) (add 1766 (c162 s h eq) (add 1769 (c163 s h eq) (add 1772 (c164 s h eq) (add 1775 (c165 s h eq) (add 1652 (c136 s h eq) (add 1781 (c166 s h eq) (add 1787 (c168 s h eq) (add 1784 (c167 s h eq) (add 1661 (c137 s h eq) (add 1571 (c345 s h eq) (add 1643 (c350 s h eq) (add 1655 (c352 s h eq) (add 1667 (c353 s h eq) (add 1748 (c354 s h eq) (add 1559 (c344 s h eq) (add 1607 (c347 s h eq) (add 1619 (c348 s h eq) (add 1631 (c349 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c956 : Cut (present s) (2^1557) (2^1747 ||| 2^1649 ||| 2^1625 ||| 2^1613 ||| 2^1601 ||| 2^1595) := propagate (add 1582 (c913 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1606 (c915 s h eq) (add 1594 (c125 s h eq) (add 1654 (c916 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1600 (c914 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1664 (c138 s h eq) (add 1796 (c169 s h eq) (add 1670 (c139 s h eq) (add 1673 (c140 s h eq) (add 2060 (c177 s h eq) (add 1676 (c141 s h eq) (add 1679 (c142 s h eq) (add 1685 (c143 s h eq) (add 1688 (c144 s h eq) (add 1691 (c145 s h eq) (add 1694 (c146 s h eq) (add 1697 (c147 s h eq) (add 1580 (c921 s h eq) (add 1700 (c148 s h eq) (add 1829 (c832 s h eq) (add 1703 (c149 s h eq) (add 1832 (c170 s h eq) (add 1835 (c171 s h eq) (add 1838 (c172 s h eq) (add 1841 (c173 s h eq) (add 1790 (c935 s h eq) (add 1604 (c128 s h eq) (add 1739 (c152 s h eq) (add 2387 (c180 s h eq) (add 1616 (c129 s h eq) (add 1745 (c155 s h eq) (add 2051 (c176 s h eq) (add 1622 (c130 s h eq) (add 1751 (c158 s h eq) (add 2393 (c181 s h eq) (add 1583 (c922 s h eq) (add 1628 (c131 s h eq) (add 1757 (c159 s h eq) (add 1577 (c920 s h eq) (add 1760 (c160 s h eq) (add 1763 (c161 s h eq) (add 1766 (c162 s h eq) (add 1769 (c163 s h eq) (add 1772 (c164 s h eq) (add 1775 (c165 s h eq) (add 1652 (c136 s h eq) (add 1781 (c166 s h eq) (add 1787 (c168 s h eq) (add 1784 (c167 s h eq) (add 1661 (c137 s h eq) (add 1570 (c954 s h eq) (add 1642 (c955 s h eq) (add 1558 (c7 s h) (add 1607 (c211 s h eq) (add 1619 (c212 s h eq) (add 1631 (c214 s h eq) (add 1655 (c217 s h eq) (add 1748 (c219 s h eq) (add 1559 (c206 s h eq) (add 1571 (c207 s h eq) (add 1667 (c218 s h eq) (add 1643 (c215 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c957 : Cut (present s) (2^1557 ||| 2^1595) (2^1747) := propagate (add 1582 (c913 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1606 (c915 s h eq) (add 1594 (c125 s h eq) (add 1654 (c916 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1600 (c914 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1558 (c209 s h eq) (add 1570 (c308 s h eq) (add 1642 (c346 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c958 : Cut (present s) (2^1557) (2^1747 ||| 2^1625 ||| 2^1613 ||| 2^1601 ||| 2^1595) := propagate (add 1648 (c133 s h eq) (add 1651 (c135 s h eq) (add 1750 (c157 s h eq) (add 1600 (c914 s h eq) (add 1744 (c154 s h eq) (add 1738 (c151 s h eq) (add 2374 (c179 s h eq) (add 1603 (c127 s h eq) (add 1654 (c916 s h eq) (add 1594 (c125 s h eq) (add 1606 (c915 s h eq) (add 2350 (c178 s h eq) (add 1579 (c123 s h eq) (add 1576 (c121 s h eq) (add 1582 (c913 s h eq) (add 1649 (c956 s h eq) (add 1558 (c216 s h eq) (add 1570 (c313 s h eq) (add 1642 (c351 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c959 : Cut (present s) (2^698 ||| 2^1557) 0 := propagate (add 468 (c929 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 678 (c933 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 417 (c923 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 474 (c930 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 429 (c925 s h eq) (add 555 (c841 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 465 (c934 s h eq) (add 489 (c931 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 426 (c924 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 594 (c932 s h eq) (add 630 (c49 s h eq) (add 696 (c428 s h eq) (add 648 (c427 s h eq) (add 513 (c425 s h eq) (add 510 (c424 s h eq) (add 507 (c423 s h eq) (add 462 (c422 s h eq) (add 459 (c421 s h eq) (add 450 (c420 s h eq) (add 1601 (c318 s h eq) (add 939 (c357 s h eq) (add 1613 (c952 s h eq) (add 405 (c953 s h eq) (add 501 (c0 s h) (add 1747 (c511 s h eq) (add 1625 (c431 s h eq) (add 1595 (c957 s h eq) (add 0 (c958 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c960 : Cut (present s) (2^1570 ||| 2^1641) (2^1625 ||| 2^1613 ||| 2^1601 ||| 2^1595) := propagate (add 1664 (c138 s h eq) (add 1796 (c169 s h eq) (add 1670 (c139 s h eq) (add 1673 (c140 s h eq) (add 2060 (c177 s h eq) (add 1676 (c141 s h eq) (add 1679 (c142 s h eq) (add 1685 (c143 s h eq) (add 1688 (c144 s h eq) (add 1691 (c145 s h eq) (add 1694 (c146 s h eq) (add 1697 (c147 s h eq) (add 1580 (c921 s h eq) (add 1700 (c148 s h eq) (add 1829 (c832 s h eq) (add 1703 (c149 s h eq) (add 1832 (c170 s h eq) (add 1835 (c171 s h eq) (add 1838 (c172 s h eq) (add 1841 (c173 s h eq) (add 1790 (c935 s h eq) (add 1604 (c128 s h eq) (add 1739 (c152 s h eq) (add 2387 (c180 s h eq) (add 1616 (c129 s h eq) (add 1745 (c155 s h eq) (add 2051 (c176 s h eq) (add 1622 (c130 s h eq) (add 1751 (c158 s h eq) (add 2393 (c181 s h eq) (add 1583 (c922 s h eq) (add 1628 (c131 s h eq) (add 1757 (c159 s h eq) (add 1577 (c920 s h eq) (add 1760 (c160 s h eq) (add 1763 (c161 s h eq) (add 1766 (c162 s h eq) (add 1769 (c163 s h eq) (add 1772 (c164 s h eq) (add 1775 (c165 s h eq) (add 1652 (c136 s h eq) (add 1781 (c166 s h eq) (add 1787 (c168 s h eq) (add 1784 (c167 s h eq) (add 1661 (c137 s h eq) (add 1667 (c497 s h eq) (add 1655 (c496 s h eq) (add 1649 (c495 s h eq) (add 1643 (c494 s h eq) (add 1571 (c307 s h eq) (add 1619 (c310 s h eq) (add 1631 (c311 s h eq) (add 1748 (c507 s h eq) (add 1559 (c504 s h eq) (add 1607 (c506 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c961 : Cut (present s) (2^1641) (2^1747 ||| 2^1625 ||| 2^1613 ||| 2^1601 ||| 2^1595) := propagate (add 1582 (c913 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1606 (c915 s h eq) (add 1594 (c125 s h eq) (add 1654 (c916 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1600 (c914 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1664 (c138 s h eq) (add 1796 (c169 s h eq) (add 1670 (c139 s h eq) (add 1673 (c140 s h eq) (add 2060 (c177 s h eq) (add 1676 (c141 s h eq) (add 1679 (c142 s h eq) (add 1685 (c143 s h eq) (add 1688 (c144 s h eq) (add 1691 (c145 s h eq) (add 1694 (c146 s h eq) (add 1697 (c147 s h eq) (add 1580 (c921 s h eq) (add 1700 (c148 s h eq) (add 1829 (c832 s h eq) (add 1703 (c149 s h eq) (add 1832 (c170 s h eq) (add 1835 (c171 s h eq) (add 1838 (c172 s h eq) (add 1841 (c173 s h eq) (add 1790 (c935 s h eq) (add 1604 (c128 s h eq) (add 1739 (c152 s h eq) (add 2387 (c180 s h eq) (add 1616 (c129 s h eq) (add 1745 (c155 s h eq) (add 2051 (c176 s h eq) (add 1622 (c130 s h eq) (add 1751 (c158 s h eq) (add 2393 (c181 s h eq) (add 1583 (c922 s h eq) (add 1628 (c131 s h eq) (add 1757 (c159 s h eq) (add 1577 (c920 s h eq) (add 1760 (c160 s h eq) (add 1763 (c161 s h eq) (add 1766 (c162 s h eq) (add 1769 (c163 s h eq) (add 1772 (c164 s h eq) (add 1775 (c165 s h eq) (add 1652 (c136 s h eq) (add 1781 (c166 s h eq) (add 1787 (c168 s h eq) (add 1784 (c167 s h eq) (add 1661 (c137 s h eq) (add 1642 (c486 s h eq) (add 1643 (c494 s h eq) (add 1649 (c495 s h eq) (add 1655 (c496 s h eq) (add 1667 (c497 s h eq) (add 1570 (c960 s h eq) (add 1558 (c7 s h) (add 1571 (c489 s h eq) (add 1748 (c498 s h eq) (add 1559 (c488 s h eq) (add 1607 (c491 s h eq) (add 1619 (c492 s h eq) (add 1631 (c493 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c962 : Cut (present s) (2^698 ||| 2^1569) 0 := propagate (add 468 (c929 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 678 (c933 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 417 (c923 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 474 (c930 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 429 (c925 s h eq) (add 555 (c841 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 465 (c934 s h eq) (add 489 (c931 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 426 (c924 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 594 (c932 s h eq) (add 630 (c49 s h eq) (add 696 (c428 s h eq) (add 648 (c427 s h eq) (add 513 (c425 s h eq) (add 510 (c424 s h eq) (add 507 (c423 s h eq) (add 462 (c422 s h eq) (add 459 (c421 s h eq) (add 450 (c420 s h eq) (add 405 (c465 s h eq) (add 501 (c478 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c963 : Cut (present s) (2^1595 ||| 2^1641) (2^1747) := propagate (add 1582 (c913 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1606 (c915 s h eq) (add 1594 (c125 s h eq) (add 1654 (c916 s h eq) (add 1603 (c127 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1600 (c914 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1642 (c486 s h eq) (add 1558 (c490 s h eq) (add 1570 (c505 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c964 : Cut (present s) (2^698 ||| 2^1613) 0 := propagate (add 939 (c226 s h eq) (add 0 (c952 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c965 : Cut (present s) (2^1641) (2^1747 ||| 2^1625 ||| 2^1613 ||| 2^1601) := propagate (add 1595 (c961 s h eq) (add 0 (c963 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c966 : Cut (present s) (2^698) 0 := propagate (add 1746 (c947 s h eq) (add 1605 (c911 s h eq) (add 1575 (c120 s h eq) (add 1578 (c122 s h eq) (add 1653 (c912 s h eq) (add 1593 (c124 s h eq) (add 1599 (c910 s h eq) (add 1602 (c126 s h eq) (add 1581 (c909 s h eq) (add 1737 (c150 s h eq) (add 1743 (c153 s h eq) (add 1749 (c156 s h eq) (add 1647 (c132 s h eq) (add 1650 (c134 s h eq) (add 468 (c929 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 678 (c933 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 417 (c923 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 474 (c930 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 429 (c925 s h eq) (add 555 (c841 s h eq) (add 684 (c53 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 465 (c934 s h eq) (add 489 (c931 s h eq) (add 726 (c61 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 426 (c924 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 594 (c932 s h eq) (add 630 (c49 s h eq) (add 1601 (c318 s h eq) (add 450 (c420 s h eq) (add 459 (c421 s h eq) (add 462 (c422 s h eq) (add 507 (c423 s h eq) (add 510 (c424 s h eq) (add 513 (c425 s h eq) (add 648 (c427 s h eq) (add 696 (c428 s h eq) (add 1557 (c959 s h eq) (add 1569 (c962 s h eq) (add 1641 (c6 s h) (add 405 (c487 s h eq) (add 501 (c0 s h) (add 1625 (c431 s h eq) (add 1613 (c964 s h eq) (add 1747 (c511 s h eq) (add 0 (c965 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c967 : Cut (present s) (2^509) 0 := propagate (add 468 (c929 s h eq) (add 417 (c923 s h eq) (add 426 (c924 s h eq) (add 429 (c925 s h eq) (add 405 (c358 s h eq) (add 648 (c373 s h eq) (add 696 (c375 s h eq) (add 0 (c854 s h eq) (nil (present s)))))))))) (by decide +kernel)
include s h eq in
private theorem c968 : Cut (present s) 0 (2^512) := propagate (add 509 (c967 s h eq) (add 500 (c16 s h eq) (add 608 (c45 s h eq) (add 2051 (c176 s h eq) (add 680 (c908 s h eq) (add 704 (c57 s h eq) (add 464 (c936 s h eq) (add 560 (c37 s h eq) (add 428 (c906 s h eq) (add 554 (c34 s h eq) (add 698 (c966 s h eq) (add 419 (c10 s h eq) (add 536 (c28 s h eq) (add 524 (c23 s h eq) (add 2060 (c177 s h eq) (add 518 (c19 s h eq) (add 515 (c951 s h eq) (add 491 (c907 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c969 : Cut (present s) (2^507) 0 := propagate (add 512 (c968 s h eq) (add 0 (c259 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c970 : Cut (present s) (2^510) 0 := propagate (add 512 (c968 s h eq) (add 0 (c260 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c971 : Cut (present s) (2^513) 0 := propagate (add 512 (c968 s h eq) (add 0 (c261 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c972 : Cut (present s) (2^696) 0 := propagate (add 512 (c968 s h eq) (add 0 (c266 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c973 : Cut (present s) (2^1667) 0 := propagate (add 512 (c968 s h eq) (add 0 (c558 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c974 : Cut (present s) (2^450) 0 := propagate (add 512 (c968 s h eq) (add 427 (c905 s h eq) (add 0 (c255 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c975 : Cut (present s) (2^459) 0 := propagate (add 512 (c968 s h eq) (add 427 (c905 s h eq) (add 0 (c324 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c976 : Cut (present s) (2^462) 0 := propagate (add 512 (c968 s h eq) (add 427 (c905 s h eq) (add 0 (c325 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c977 : Cut (present s) (2^501) 0 := propagate (add 512 (c968 s h eq) (add 427 (c905 s h eq) (add 0 (c326 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c978 : Cut (present s) (2^1641) 0 := propagate (add 468 (c929 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 678 (c933 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 513 (c971 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 417 (c923 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1965 (c174 s h eq) (add 1323 (c118 s h eq) (add 474 (c930 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 429 (c925 s h eq) (add 555 (c841 s h eq) (add 684 (c53 s h eq) (add 462 (c976 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 459 (c975 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 450 (c974 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 501 (c977 s h eq) (add 696 (c972 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 465 (c934 s h eq) (add 507 (c969 s h eq) (add 489 (c931 s h eq) (add 726 (c61 s h eq) (add 510 (c970 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 426 (c924 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 2037 (c175 s h eq) (add 594 (c932 s h eq) (add 630 (c49 s h eq) (add 1664 (c138 s h eq) (add 1796 (c169 s h eq) (add 1670 (c139 s h eq) (add 1673 (c140 s h eq) (add 2060 (c177 s h eq) (add 1676 (c141 s h eq) (add 1679 (c142 s h eq) (add 1685 (c143 s h eq) (add 1688 (c144 s h eq) (add 1691 (c145 s h eq) (add 1694 (c146 s h eq) (add 1697 (c147 s h eq) (add 1580 (c921 s h eq) (add 1700 (c148 s h eq) (add 1829 (c832 s h eq) (add 1703 (c149 s h eq) (add 1832 (c170 s h eq) (add 1835 (c171 s h eq) (add 1838 (c172 s h eq) (add 1841 (c173 s h eq) (add 1790 (c935 s h eq) (add 1604 (c128 s h eq) (add 1739 (c152 s h eq) (add 2387 (c180 s h eq) (add 1616 (c129 s h eq) (add 1745 (c155 s h eq) (add 2051 (c176 s h eq) (add 1622 (c130 s h eq) (add 1751 (c158 s h eq) (add 2393 (c181 s h eq) (add 1583 (c922 s h eq) (add 1628 (c131 s h eq) (add 1757 (c159 s h eq) (add 1577 (c920 s h eq) (add 1760 (c160 s h eq) (add 1763 (c161 s h eq) (add 1766 (c162 s h eq) (add 1769 (c163 s h eq) (add 1772 (c164 s h eq) (add 1775 (c165 s h eq) (add 1667 (c973 s h eq) (add 1652 (c136 s h eq) (add 1781 (c166 s h eq) (add 1787 (c168 s h eq) (add 1784 (c167 s h eq) (add 1661 (c137 s h eq) (add 405 (c487 s h eq) (add 1643 (c494 s h eq) (add 1649 (c495 s h eq) (add 1655 (c496 s h eq) (add 648 (c0 s h) (add 1613 (c264 s h eq) (add 1601 (c329 s h eq) (add 1625 (c433 s h eq) (add 1747 (c965 s h eq) (add 1571 (c445 s h eq) (add 1619 (c449 s h eq) (add 1631 (c451 s h eq) (add 1748 (c454 s h eq) (add 1559 (c508 s h eq) (add 1595 (c509 s h eq) (add 1607 (c510 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c979 : Cut (present s) (2^1747) 0 := propagate (add 468 (c929 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 678 (c933 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c50 s h eq) (add 531 (c25 s h eq) (add 513 (c971 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 417 (c923 s h eq) (add 546 (c31 s h eq) (add 675 (c51 s h eq) (add 1323 (c118 s h eq) (add 474 (c930 s h eq) (add 423 (c11 s h eq) (add 552 (c32 s h eq) (add 681 (c52 s h eq) (add 429 (c925 s h eq) (add 555 (c841 s h eq) (add 684 (c53 s h eq) (add 462 (c976 s h eq) (add 558 (c35 s h eq) (add 561 (c38 s h eq) (add 564 (c39 s h eq) (add 459 (c975 s h eq) (add 441 (c12 s h eq) (add 570 (c40 s h eq) (add 699 (c54 s h eq) (add 702 (c55 s h eq) (add 705 (c58 s h eq) (add 450 (c974 s h eq) (add 708 (c59 s h eq) (add 585 (c41 s h eq) (add 501 (c977 s h eq) (add 696 (c972 s h eq) (add 1233 (c116 s h eq) (add 720 (c60 s h eq) (add 465 (c934 s h eq) (add 507 (c969 s h eq) (add 489 (c931 s h eq) (add 726 (c61 s h eq) (add 510 (c970 s h eq) (add 603 (c42 s h eq) (add 606 (c43 s h eq) (add 609 (c46 s h eq) (add 612 (c47 s h eq) (add 426 (c924 s h eq) (add 618 (c48 s h eq) (add 495 (c13 s h eq) (add 498 (c14 s h eq) (add 594 (c932 s h eq) (add 630 (c49 s h eq) (add 1746 (c947 s h eq) (add 1605 (c911 s h eq) (add 1575 (c120 s h eq) (add 1578 (c122 s h eq) (add 1965 (c174 s h eq) (add 1653 (c912 s h eq) (add 1593 (c124 s h eq) (add 1599 (c910 s h eq) (add 1602 (c126 s h eq) (add 1581 (c909 s h eq) (add 1737 (c150 s h eq) (add 1743 (c153 s h eq) (add 1641 (c978 s h eq) (add 1749 (c156 s h eq) (add 2037 (c175 s h eq) (add 1647 (c132 s h eq) (add 1650 (c134 s h eq) (add 405 (c456 s h eq) (add 1569 (c466 s h eq) (add 648 (c0 s h) (add 1557 (c6 s h) (add 0 (c583 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c980 : Cut (present s) (2^1642) (2^1625 ||| 2^1613 ||| 2^1601 ||| 2^1595) := propagate (add 1747 (c979 s h eq) (add 1650 (c134 s h eq) (add 1647 (c132 s h eq) (add 1749 (c156 s h eq) (add 1641 (c978 s h eq) (add 1743 (c153 s h eq) (add 1737 (c150 s h eq) (add 1581 (c909 s h eq) (add 1602 (c126 s h eq) (add 1599 (c910 s h eq) (add 1593 (c124 s h eq) (add 1653 (c912 s h eq) (add 1578 (c122 s h eq) (add 1575 (c120 s h eq) (add 1605 (c911 s h eq) (add 1746 (c947 s h eq) (add 630 (c49 s h eq) (add 594 (c932 s h eq) (add 2037 (c175 s h eq) (add 498 (c14 s h eq) (add 495 (c13 s h eq) (add 618 (c48 s h eq) (add 426 (c924 s h eq) (add 612 (c47 s h eq) (add 609 (c46 s h eq) (add 606 (c43 s h eq) (add 603 (c42 s h eq) (add 510 (c970 s h eq) (add 726 (c61 s h eq) (add 489 (c931 s h eq) (add 507 (c969 s h eq) (add 465 (c934 s h eq) (add 720 (c60 s h eq) (add 1233 (c116 s h eq) (add 696 (c972 s h eq) (add 501 (c977 s h eq) (add 585 (c41 s h eq) (add 708 (c59 s h eq) (add 450 (c974 s h eq) (add 705 (c58 s h eq) (add 702 (c55 s h eq) (add 699 (c54 s h eq) (add 570 (c40 s h eq) (add 441 (c12 s h eq) (add 459 (c975 s h eq) (add 564 (c39 s h eq) (add 561 (c38 s h eq) (add 558 (c35 s h eq) (add 462 (c976 s h eq) (add 684 (c53 s h eq) (add 555 (c841 s h eq) (add 429 (c925 s h eq) (add 681 (c52 s h eq) (add 552 (c32 s h eq) (add 423 (c11 s h eq) (add 474 (c930 s h eq) (add 1323 (c118 s h eq) (add 1965 (c174 s h eq) (add 675 (c51 s h eq) (add 546 (c31 s h eq) (add 417 (c923 s h eq) (add 540 (c30 s h eq) (add 537 (c29 s h eq) (add 534 (c26 s h eq) (add 513 (c971 s h eq) (add 531 (c25 s h eq) (add 654 (c50 s h eq) (add 525 (c24 s h eq) (add 522 (c21 s h eq) (add 678 (c933 s h eq) (add 519 (c20 s h eq) (add 516 (c17 s h eq) (add 468 (c929 s h eq) (add 1664 (c138 s h eq) (add 1796 (c169 s h eq) (add 1670 (c139 s h eq) (add 1673 (c140 s h eq) (add 2060 (c177 s h eq) (add 1676 (c141 s h eq) (add 1679 (c142 s h eq) (add 1685 (c143 s h eq) (add 1688 (c144 s h eq) (add 1691 (c145 s h eq) (add 1694 (c146 s h eq) (add 1697 (c147 s h eq) (add 1580 (c921 s h eq) (add 1700 (c148 s h eq) (add 1829 (c832 s h eq) (add 1703 (c149 s h eq) (add 1832 (c170 s h eq) (add 1835 (c171 s h eq) (add 1838 (c172 s h eq) (add 1841 (c173 s h eq) (add 1790 (c935 s h eq) (add 1604 (c128 s h eq) (add 1739 (c152 s h eq) (add 2387 (c180 s h eq) (add 1616 (c129 s h eq) (add 1745 (c155 s h eq) (add 2051 (c176 s h eq) (add 1622 (c130 s h eq) (add 1751 (c158 s h eq) (add 2393 (c181 s h eq) (add 1583 (c922 s h eq) (add 1628 (c131 s h eq) (add 1757 (c159 s h eq) (add 1577 (c920 s h eq) (add 1760 (c160 s h eq) (add 1763 (c161 s h eq) (add 1766 (c162 s h eq) (add 1769 (c163 s h eq) (add 1772 (c164 s h eq) (add 1775 (c165 s h eq) (add 1667 (c973 s h eq) (add 1652 (c136 s h eq) (add 1781 (c166 s h eq) (add 1787 (c168 s h eq) (add 1784 (c167 s h eq) (add 1661 (c137 s h eq) (add 1557 (c958 s h eq) (add 1569 (c6 s h) (add 405 (c465 s h eq) (add 648 (c0 s h) (add 1643 (c653 s h eq) (add 1649 (c476 s h eq) (add 1619 (c475 s h eq) (add 1655 (c470 s h eq) (add 1631 (c469 s h eq) (add 1571 (c464 s h eq) (add 1748 (c482 s h eq) (add 1559 (c471 s h eq) (add 1607 (c472 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c981 : Cut (present s) 0 (2^1625 ||| 2^1613 ||| 2^1601 ||| 2^1595) := propagate (add 1661 (c137 s h eq) (add 1784 (c167 s h eq) (add 1787 (c168 s h eq) (add 1781 (c166 s h eq) (add 1652 (c136 s h eq) (add 1667 (c973 s h eq) (add 1775 (c165 s h eq) (add 1772 (c164 s h eq) (add 1769 (c163 s h eq) (add 1766 (c162 s h eq) (add 1763 (c161 s h eq) (add 1760 (c160 s h eq) (add 1577 (c920 s h eq) (add 1757 (c159 s h eq) (add 1628 (c131 s h eq) (add 1583 (c922 s h eq) (add 2393 (c181 s h eq) (add 1751 (c158 s h eq) (add 1622 (c130 s h eq) (add 2051 (c176 s h eq) (add 1745 (c155 s h eq) (add 1616 (c129 s h eq) (add 2387 (c180 s h eq) (add 1739 (c152 s h eq) (add 1604 (c128 s h eq) (add 1790 (c935 s h eq) (add 1841 (c173 s h eq) (add 1838 (c172 s h eq) (add 1835 (c171 s h eq) (add 1832 (c170 s h eq) (add 1703 (c149 s h eq) (add 1829 (c832 s h eq) (add 1700 (c148 s h eq) (add 1580 (c921 s h eq) (add 1697 (c147 s h eq) (add 1694 (c146 s h eq) (add 1691 (c145 s h eq) (add 1688 (c144 s h eq) (add 1685 (c143 s h eq) (add 1679 (c142 s h eq) (add 1676 (c141 s h eq) (add 2060 (c177 s h eq) (add 1673 (c140 s h eq) (add 1670 (c139 s h eq) (add 1796 (c169 s h eq) (add 1664 (c138 s h eq) (add 1648 (c133 s h eq) (add 1651 (c135 s h eq) (add 1750 (c157 s h eq) (add 1600 (c914 s h eq) (add 1744 (c154 s h eq) (add 1738 (c151 s h eq) (add 2374 (c179 s h eq) (add 1603 (c127 s h eq) (add 1654 (c916 s h eq) (add 1594 (c125 s h eq) (add 1606 (c915 s h eq) (add 2350 (c178 s h eq) (add 1579 (c123 s h eq) (add 1576 (c121 s h eq) (add 1747 (c979 s h eq) (add 1582 (c913 s h eq) (add 630 (c49 s h eq) (add 594 (c932 s h eq) (add 2037 (c175 s h eq) (add 498 (c14 s h eq) (add 495 (c13 s h eq) (add 618 (c48 s h eq) (add 426 (c924 s h eq) (add 612 (c47 s h eq) (add 609 (c46 s h eq) (add 606 (c43 s h eq) (add 603 (c42 s h eq) (add 510 (c970 s h eq) (add 726 (c61 s h eq) (add 489 (c931 s h eq) (add 507 (c969 s h eq) (add 465 (c934 s h eq) (add 720 (c60 s h eq) (add 1233 (c116 s h eq) (add 696 (c972 s h eq) (add 501 (c977 s h eq) (add 585 (c41 s h eq) (add 708 (c59 s h eq) (add 450 (c974 s h eq) (add 705 (c58 s h eq) (add 702 (c55 s h eq) (add 699 (c54 s h eq) (add 570 (c40 s h eq) (add 441 (c12 s h eq) (add 459 (c975 s h eq) (add 564 (c39 s h eq) (add 561 (c38 s h eq) (add 558 (c35 s h eq) (add 462 (c976 s h eq) (add 684 (c53 s h eq) (add 555 (c841 s h eq) (add 429 (c925 s h eq) (add 681 (c52 s h eq) (add 552 (c32 s h eq) (add 423 (c11 s h eq) (add 474 (c930 s h eq) (add 1323 (c118 s h eq) (add 1965 (c174 s h eq) (add 675 (c51 s h eq) (add 546 (c31 s h eq) (add 417 (c923 s h eq) (add 540 (c30 s h eq) (add 537 (c29 s h eq) (add 534 (c26 s h eq) (add 513 (c971 s h eq) (add 531 (c25 s h eq) (add 654 (c50 s h eq) (add 525 (c24 s h eq) (add 522 (c21 s h eq) (add 678 (c933 s h eq) (add 519 (c20 s h eq) (add 516 (c17 s h eq) (add 468 (c929 s h eq) (add 1650 (c134 s h eq) (add 1647 (c132 s h eq) (add 1749 (c156 s h eq) (add 1641 (c978 s h eq) (add 1743 (c153 s h eq) (add 1737 (c150 s h eq) (add 1581 (c909 s h eq) (add 1602 (c126 s h eq) (add 1599 (c910 s h eq) (add 1593 (c124 s h eq) (add 1653 (c912 s h eq) (add 1578 (c122 s h eq) (add 1575 (c120 s h eq) (add 1605 (c911 s h eq) (add 1746 (c947 s h eq) (add 1557 (c958 s h eq) (add 1569 (c6 s h) (add 1570 (c463 s h eq) (add 1571 (c464 s h eq) (add 405 (c465 s h eq) (add 1631 (c469 s h eq) (add 1655 (c470 s h eq) (add 1619 (c475 s h eq) (add 1649 (c476 s h eq) (add 648 (c0 s h) (add 1643 (c653 s h eq) (add 1642 (c980 s h eq) (add 1558 (c7 s h) (add 1559 (c467 s h eq) (add 1607 (c468 s h eq) (add 1748 (c477 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c982 : Cut (present s) (2^405) 0 := propagate (add 1746 (c947 s h eq) (add 1605 (c911 s h eq) (add 1575 (c120 s h eq) (add 1578 (c122 s h eq) (add 1965 (c174 s h eq) (add 1653 (c912 s h eq) (add 1593 (c124 s h eq) (add 1599 (c910 s h eq) (add 1602 (c126 s h eq) (add 1581 (c909 s h eq) (add 1737 (c150 s h eq) (add 1743 (c153 s h eq) (add 1641 (c978 s h eq) (add 1749 (c156 s h eq) (add 2037 (c175 s h eq) (add 1647 (c132 s h eq) (add 1650 (c134 s h eq) (add 1569 (c465 s h eq) (add 1557 (c953 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c983 : Cut (present s) 0 (2^648) := propagate (add 405 (c982 s h eq) (add 630 (c49 s h eq) (add 594 (c932 s h eq) (add 2037 (c175 s h eq) (add 498 (c14 s h eq) (add 495 (c13 s h eq) (add 618 (c48 s h eq) (add 426 (c924 s h eq) (add 612 (c47 s h eq) (add 609 (c46 s h eq) (add 606 (c43 s h eq) (add 603 (c42 s h eq) (add 510 (c970 s h eq) (add 726 (c61 s h eq) (add 489 (c931 s h eq) (add 507 (c969 s h eq) (add 465 (c934 s h eq) (add 720 (c60 s h eq) (add 1233 (c116 s h eq) (add 696 (c972 s h eq) (add 501 (c977 s h eq) (add 585 (c41 s h eq) (add 708 (c59 s h eq) (add 450 (c974 s h eq) (add 705 (c58 s h eq) (add 702 (c55 s h eq) (add 699 (c54 s h eq) (add 570 (c40 s h eq) (add 441 (c12 s h eq) (add 459 (c975 s h eq) (add 564 (c39 s h eq) (add 561 (c38 s h eq) (add 558 (c35 s h eq) (add 462 (c976 s h eq) (add 684 (c53 s h eq) (add 555 (c841 s h eq) (add 429 (c925 s h eq) (add 681 (c52 s h eq) (add 552 (c32 s h eq) (add 423 (c11 s h eq) (add 474 (c930 s h eq) (add 1323 (c118 s h eq) (add 1965 (c174 s h eq) (add 675 (c51 s h eq) (add 546 (c31 s h eq) (add 417 (c923 s h eq) (add 540 (c30 s h eq) (add 537 (c29 s h eq) (add 534 (c26 s h eq) (add 513 (c971 s h eq) (add 531 (c25 s h eq) (add 654 (c50 s h eq) (add 525 (c24 s h eq) (add 522 (c21 s h eq) (add 678 (c933 s h eq) (add 519 (c20 s h eq) (add 516 (c17 s h eq) (add 468 (c929 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c984 : Cut (present s) (2^1601) 0 := propagate (add 648 (c983 s h eq) (add 0 (c329 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c985 : Cut (present s) (2^1625) 0 := propagate (add 648 (c983 s h eq) (add 0 (c433 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c986 : Cut (present s) (2^1557) 0 := propagate (add 648 (c983 s h eq) (add 0 (c583 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c987 : Cut (present s) 0 (2^1569) := propagate (add 1557 (c986 s h eq) (add 1650 (c134 s h eq) (add 1647 (c132 s h eq) (add 2037 (c175 s h eq) (add 1749 (c156 s h eq) (add 1641 (c978 s h eq) (add 1743 (c153 s h eq) (add 1737 (c150 s h eq) (add 1581 (c909 s h eq) (add 1602 (c126 s h eq) (add 1599 (c910 s h eq) (add 1593 (c124 s h eq) (add 1653 (c912 s h eq) (add 1965 (c174 s h eq) (add 1578 (c122 s h eq) (add 1575 (c120 s h eq) (add 1605 (c911 s h eq) (add 1746 (c947 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c988 : Cut (present s) (2^1570) 0 := propagate (add 1569 (c987 s h eq) (add 0 (c463 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c989 : Cut (present s) (2^1595) 0 := propagate (add 1569 (c987 s h eq) (add 1582 (c913 s h eq) (add 1747 (c979 s h eq) (add 1576 (c121 s h eq) (add 1579 (c123 s h eq) (add 2350 (c178 s h eq) (add 1606 (c915 s h eq) (add 1594 (c125 s h eq) (add 1654 (c916 s h eq) (add 1603 (c127 s h eq) (add 1570 (c988 s h eq) (add 2374 (c179 s h eq) (add 1738 (c151 s h eq) (add 1744 (c154 s h eq) (add 1600 (c914 s h eq) (add 1750 (c157 s h eq) (add 1651 (c135 s h eq) (add 1648 (c133 s h eq) (add 1642 (c481 s h eq) (add 1558 (c474 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c990 : Cut (present s) (2^1613) 0 := propagate (add 648 (c983 s h eq) (add 0 (c264 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c991 : Cut (present s) 0 0 := propagate (add 1625 (c985 s h eq) (add 1595 (c989 s h eq) (add 1601 (c984 s h eq) (add 1613 (c990 s h eq) (add 0 (c981 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
theorem close : False := c991 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch14x19
