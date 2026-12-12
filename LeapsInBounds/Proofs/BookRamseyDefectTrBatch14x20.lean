module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch14x20
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 14) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 8724818016)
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
private theorem c9 : Cut (present s) (2^423) 0 := oneCut s h eq 423 5133 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^441) 0 := oneCut s h eq 441 5139 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^490) 0 := oneCut s h eq 490 5281 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^491) 0 := oneCut s h eq 491 5281 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^495) 0 := oneCut s h eq 495 5125 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^501) 0 := oneCut s h eq 501 5157 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^508) 0 := oneCut s h eq 508 5281 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^509) 0 := oneCut s h eq 509 5281 (by decide +kernel)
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
private theorem c25 : Cut (present s) (2^531) 0 := oneCut s h eq 531 5137 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^534) 0 := oneCut s h eq 534 1040 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^535) 0 := oneCut s h eq 535 1040 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^536) 0 := oneCut s h eq 536 1040 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^537) 0 := oneCut s h eq 537 1040 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^540) 0 := oneCut s h eq 540 5172 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^546) 0 := oneCut s h eq 546 1040 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^555) 0 := oneCut s h eq 555 5169 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^558) 0 := oneCut s h eq 558 1040 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^559) 0 := oneCut s h eq 559 1040 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^560) 0 := oneCut s h eq 560 1040 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^561) 0 := oneCut s h eq 561 1040 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^564) 0 := oneCut s h eq 564 1028 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^570) 0 := oneCut s h eq 570 1028 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^585) 0 := oneCut s h eq 585 1088 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^603) 0 := oneCut s h eq 603 1088 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^606) 0 := oneCut s h eq 606 1088 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^607) 0 := oneCut s h eq 607 1088 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^608) 0 := oneCut s h eq 608 1088 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^609) 0 := oneCut s h eq 609 1088 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^612) 0 := oneCut s h eq 612 5132 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^618) 0 := oneCut s h eq 618 1088 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^630) 0 := oneCut s h eq 630 5138 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^654) 0 := oneCut s h eq 654 1088 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^675) 0 := oneCut s h eq 675 1025 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^681) 0 := oneCut s h eq 681 4323 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^684) 0 := oneCut s h eq 684 5348 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^699) 0 := oneCut s h eq 699 4329 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^702) 0 := oneCut s h eq 702 1088 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^703) 0 := oneCut s h eq 703 1088 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^704) 0 := oneCut s h eq 704 1088 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^705) 0 := oneCut s h eq 705 4323 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^708) 0 := oneCut s h eq 708 4204 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^720) 0 := oneCut s h eq 720 5360 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^726) 0 := oneCut s h eq 726 4210 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^807) 0 := oneCut s h eq 807 5388 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^809) 0 := oneCut s h eq 809 5388 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^811) 0 := oneCut s h eq 811 5382 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^825) 0 := oneCut s h eq 825 5394 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^827) 0 := oneCut s h eq 827 5394 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^835) 0 := oneCut s h eq 835 5382 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^846) 0 := oneCut s h eq 846 5394 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^848) 0 := oneCut s h eq 848 5394 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^852) 0 := oneCut s h eq 852 5388 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^854) 0 := oneCut s h eq 854 5388 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^859) 0 := oneCut s h eq 859 5382 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^874) 0 := oneCut s h eq 874 5410 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^880) 0 := oneCut s h eq 880 1056 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^901) 0 := oneCut s h eq 901 1028 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^904) 0 := oneCut s h eq 904 1028 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^915) 0 := oneCut s h eq 915 1056 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^916) 0 := oneCut s h eq 916 1056 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^917) 0 := oneCut s h eq 917 1056 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^919) 0 := oneCut s h eq 919 5138 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^922) 0 := oneCut s h eq 922 5139 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^925) 0 := oneCut s h eq 925 1056 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^928) 0 := oneCut s h eq 928 4149 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^939) 0 := oneCut s h eq 939 1056 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^940) 0 := oneCut s h eq 940 1056 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^941) 0 := oneCut s h eq 941 1056 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^943) 0 := oneCut s h eq 943 5170 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^946) 0 := oneCut s h eq 946 1056 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^949) 0 := oneCut s h eq 949 1028 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^952) 0 := oneCut s h eq 952 4149 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^970) 0 := oneCut s h eq 970 1088 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^976) 0 := oneCut s h eq 976 5189 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^987) 0 := oneCut s h eq 987 1088 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^988) 0 := oneCut s h eq 988 1088 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^989) 0 := oneCut s h eq 989 1088 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^991) 0 := oneCut s h eq 991 1088 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^994) 0 := oneCut s h eq 994 1088 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^997) 0 := oneCut s h eq 997 5132 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^1000) 0 := oneCut s h eq 1000 4173 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^1015) 0 := oneCut s h eq 1015 1026 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^1018) 0 := oneCut s h eq 1018 4179 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^1035) 0 := oneCut s h eq 1035 1088 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^1036) 0 := oneCut s h eq 1036 1088 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^1037) 0 := oneCut s h eq 1037 1088 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^1039) 0 := oneCut s h eq 1039 1026 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^1042) 0 := oneCut s h eq 1042 4179 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^1045) 0 := oneCut s h eq 1045 5196 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^1060) 0 := oneCut s h eq 1060 5217 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^1081) 0 := oneCut s h eq 1081 5480 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^1084) 0 := oneCut s h eq 1084 1088 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^1105) 0 := oneCut s h eq 1105 5488 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^1108) 0 := oneCut s h eq 1108 4209 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^1233) 0 := oneCut s h eq 1233 1088 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^1282) 0 := oneCut s h eq 1282 1088 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^1323) 0 := oneCut s h eq 1323 1056 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^1327) 0 := oneCut s h eq 1327 1040 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 5644 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 5644 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5644 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5644 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 5650 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 5650 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 5650 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 5650 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^1616) 0 := oneCut s h eq 1616 5650 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^1622) 0 := oneCut s h eq 1622 5644 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^1628) 0 := oneCut s h eq 1628 5656 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 1056 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 1056 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^1649) 0 := oneCut s h eq 1649 1056 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^1653) 0 := oneCut s h eq 1653 1056 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^1654) 0 := oneCut s h eq 1654 1056 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^1655) 0 := oneCut s h eq 1655 1056 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^1661) 0 := oneCut s h eq 1661 5672 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^1670) 0 := oneCut s h eq 1670 5132 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^1673) 0 := oneCut s h eq 1673 5133 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^1676) 0 := oneCut s h eq 1676 5164 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^1679) 0 := oneCut s h eq 1679 1056 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^1685) 0 := oneCut s h eq 1685 1056 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^1688) 0 := oneCut s h eq 1688 1040 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^1691) 0 := oneCut s h eq 1691 1040 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^1694) 0 := oneCut s h eq 1694 1056 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^1697) 0 := oneCut s h eq 1697 4149 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^1700) 0 := oneCut s h eq 1700 1040 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^1703) 0 := oneCut s h eq 1703 4149 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 1088 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 1088 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^1739) 0 := oneCut s h eq 1739 1088 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 1088 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 1088 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^1751) 0 := oneCut s h eq 1751 1088 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^1757) 0 := oneCut s h eq 1757 1088 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^1760) 0 := oneCut s h eq 1760 1088 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^1763) 0 := oneCut s h eq 1763 1088 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^1766) 0 := oneCut s h eq 1766 1032 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^1769) 0 := oneCut s h eq 1769 4173 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^1772) 0 := oneCut s h eq 1772 1032 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^1775) 0 := oneCut s h eq 1775 4173 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^1781) 0 := oneCut s h eq 1781 5201 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^1784) 0 := oneCut s h eq 1784 5138 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^1787) 0 := oneCut s h eq 1787 4179 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^1796) 0 := oneCut s h eq 1796 5202 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^1829) 0 := oneCut s h eq 1829 5217 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^1832) 0 := oneCut s h eq 1832 5730 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^1835) 0 := oneCut s h eq 1835 1088 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^1838) 0 := oneCut s h eq 1838 5732 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^1841) 0 := oneCut s h eq 1841 4197 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^1965) 0 := oneCut s h eq 1965 1088 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 1056 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^2051) 0 := oneCut s h eq 2051 1088 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^2060) 0 := oneCut s h eq 2060 1028 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 1088 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 1056 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 1088 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^2393) 0 := oneCut s h eq 2393 1056 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^418 ||| 2^419) 0 := pairCut s h eq 419 418 8454273 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^418 ||| 2^500) 0 := pairCut s h eq 500 418 75502644 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^418 ||| 2^512) 0 := pairCut s h eq 512 418 142617685 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^418 ||| 2^515) 0 := pairCut s h eq 515 418 8454273 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^418 ||| 2^554) 0 := pairCut s h eq 554 418 75502644 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^418 ||| 2^698) 0 := pairCut s h eq 698 418 340333769 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^405 ||| 2^418) 0 := pairCut s h eq 405 418 8454273 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^417 ||| 2^418) 0 := pairCut s h eq 417 418 8454273 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^428 ||| 2^1582) 0 := pairCut s h eq 1582 428 67640332 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^428 ||| 2^1600) 0 := pairCut s h eq 1600 428 75503152 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^428 ||| 2^1606) 0 := pairCut s h eq 1606 428 75503152 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^428 ||| 2^1651) 0 := pairCut s h eq 1651 428 134485552 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^428 ||| 2^1744) 0 := pairCut s h eq 1744 428 75503169 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^426 ||| 2^428) 0 := pairCut s h eq 426 428 67377292 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^428 ||| 2^429) 0 := pairCut s h eq 429 428 67376269 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^418 ||| 2^428 ||| 2^450) 0 := manyCut s h eq {418,428,450} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^418 ||| 2^459) 0 := pairCut s h eq 459 418 8454273 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^418 ||| 2^428 ||| 2^462) 0 := manyCut s h eq {418,428,462} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^428 ||| 2^465) 0 := pairCut s h eq 465 428 75502673 (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^428 ||| 2^468) 0 := pairCut s h eq 468 428 67376268 (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^428 ||| 2^474) 0 := pairCut s h eq 474 428 67376270 (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^428 ||| 2^489) 0 := pairCut s h eq 489 428 142611473 (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^428 ||| 2^498) 0 := pairCut s h eq 498 428 67378436 (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) (2^418 ||| 2^507) 0 := pairCut s h eq 507 418 8454273 (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^428 ||| 2^510) 0 := pairCut s h eq 510 428 142617685 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^428 ||| 2^513) 0 := pairCut s h eq 513 428 142611537 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^428 ||| 2^552) 0 := pairCut s h eq 552 428 142612016 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^428 ||| 2^594) 0 := pairCut s h eq 594 428 340137158 (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^418 ||| 2^428 ||| 2^648) 0 := manyCut s h eq {418,428,648} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^428 ||| 2^678) 0 := pairCut s h eq 678 428 142611473 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^418 ||| 2^428 ||| 2^696) 0 := manyCut s h eq {418,428,696} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^464 ||| 2^831) 0 := pairCut s h eq 831 464 135271716 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^464 ||| 2^849) 0 := pairCut s h eq 849 464 67247122 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^464 ||| 2^855) 0 := pairCut s h eq 855 464 135271716 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^464 ||| 2^936) 0 := pairCut s h eq 936 464 135271716 (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^464 ||| 2^1011) 0 := pairCut s h eq 1011 464 135271745 (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^464 ||| 2^833) 0 := pairCut s h eq 833 464 75502884 (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^464 ||| 2^851) 0 := pairCut s h eq 851 464 67247122 (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^464 ||| 2^857) 0 := pairCut s h eq 857 464 75502884 (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) (2^464 ||| 2^938) 0 := pairCut s h eq 938 464 135271716 (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^464 ||| 2^1013) 0 := pairCut s h eq 1013 464 75502913 (by decide +kernel)
include s h eq in
private theorem c215 : Cut (present s) (2^464 ||| 2^1642) 0 := pairCut s h eq 1642 464 470947361 (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^464 ||| 2^1651) 0 := pairCut s h eq 1651 464 470947364 (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^464 ||| 2^1744) 0 := pairCut s h eq 1744 464 75502661 (by decide +kernel)
include s h eq in
private theorem c218 : Cut (present s) (2^418 ||| 2^426 ||| 2^464) 0 := manyCut s h eq {418,426,464} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) (2^429 ||| 2^464) 0 := pairCut s h eq 429 464 75502661 (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^450 ||| 2^464) 0 := pairCut s h eq 450 464 68162706 (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^462 ||| 2^464) 0 := pairCut s h eq 462 464 68163730 (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^464 ||| 2^465) 0 := pairCut s h eq 465 464 68162707 (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) (2^418 ||| 2^464 ||| 2^468) 0 := manyCut s h eq {418,464,468} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) (2^464 ||| 2^474) 0 := pairCut s h eq 474 464 68162714 (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) (2^418 ||| 2^489) 0 := pairCut s h eq 489 418 8454273 (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^464 ||| 2^498) 0 := pairCut s h eq 498 464 142611748 (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^464 ||| 2^507) 0 := pairCut s h eq 507 464 142611461 (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^464 ||| 2^510) 0 := pairCut s h eq 510 464 142617685 (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^464 ||| 2^513) 0 := pairCut s h eq 513 464 142611525 (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) (2^418 ||| 2^552) 0 := pairCut s h eq 552 418 142611508 (by decide +kernel)
include s h eq in
private theorem c231 : Cut (present s) (2^418 ||| 2^464 ||| 2^594) 0 := manyCut s h eq {418,464,594} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c232 : Cut (present s) (2^464 ||| 2^648) 0 := pairCut s h eq 648 464 341316824 (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^418 ||| 2^464 ||| 2^678) 0 := manyCut s h eq {418,464,678} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) (2^464 ||| 2^696) 0 := pairCut s h eq 696 464 142611461 (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^427 ||| 2^428) 0 := pairCut s h eq 428 427 67376268 (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) (2^427 ||| 2^500) 0 := pairCut s h eq 500 427 67378308 (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^427 ||| 2^512) 0 := pairCut s h eq 512 427 142617685 (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^427 ||| 2^515) 0 := pairCut s h eq 515 427 75502673 (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) (2^427 ||| 2^680) 0 := pairCut s h eq 680 427 75502609 (by decide +kernel)
include s h eq in
private theorem c240 : Cut (present s) (2^427 ||| 2^1581) 0 := pairCut s h eq 1581 427 67640332 (by decide +kernel)
include s h eq in
private theorem c241 : Cut (present s) (2^427 ||| 2^1599) 0 := pairCut s h eq 1599 427 134485552 (by decide +kernel)
include s h eq in
private theorem c242 : Cut (present s) (2^427 ||| 2^1605) 0 := pairCut s h eq 1605 427 134485552 (by decide +kernel)
include s h eq in
private theorem c243 : Cut (present s) (2^427 ||| 2^1650) 0 := pairCut s h eq 1650 427 134485552 (by decide +kernel)
include s h eq in
private theorem c244 : Cut (present s) (2^427 ||| 2^1743) 0 := pairCut s h eq 1743 427 134485569 (by decide +kernel)
include s h eq in
private theorem c245 : Cut (present s) (2^427 ||| 2^1582) 0 := pairCut s h eq 1582 427 67640332 (by decide +kernel)
include s h eq in
private theorem c246 : Cut (present s) (2^427 ||| 2^1600) 0 := pairCut s h eq 1600 427 75503152 (by decide +kernel)
include s h eq in
private theorem c247 : Cut (present s) (2^427 ||| 2^1606) 0 := pairCut s h eq 1606 427 75503152 (by decide +kernel)
include s h eq in
private theorem c248 : Cut (present s) (2^427 ||| 2^1651) 0 := pairCut s h eq 1651 427 134485552 (by decide +kernel)
include s h eq in
private theorem c249 : Cut (present s) (2^427 ||| 2^1744) 0 := pairCut s h eq 1744 427 75503169 (by decide +kernel)
include s h eq in
private theorem c250 : Cut (present s) (2^426 ||| 2^427) 0 := pairCut s h eq 426 427 67377292 (by decide +kernel)
include s h eq in
private theorem c251 : Cut (present s) (2^427 ||| 2^429) 0 := pairCut s h eq 429 427 67376269 (by decide +kernel)
include s h eq in
private theorem c252 : Cut (present s) (2^427 ||| 2^1577) 0 := pairCut s h eq 1577 427 67640332 (by decide +kernel)
include s h eq in
private theorem c253 : Cut (present s) (2^427 ||| 2^1580) 0 := pairCut s h eq 1580 427 67640332 (by decide +kernel)
include s h eq in
private theorem c254 : Cut (present s) (2^427 ||| 2^1583) 0 := pairCut s h eq 1583 427 67640332 (by decide +kernel)
include s h eq in
private theorem c255 : Cut (present s) (2^427 ||| 2^936) 0 := pairCut s h eq 936 427 470553904 (by decide +kernel)
include s h eq in
private theorem c256 : Cut (present s) (2^427 ||| 2^938) 0 := pairCut s h eq 938 427 470553904 (by decide +kernel)
include s h eq in
private theorem c257 : Cut (present s) (2^405 ||| 2^419) 0 := pairCut s h eq 405 419 8454273 (by decide +kernel)
include s h eq in
private theorem c258 : Cut (present s) (2^417 ||| 2^419) 0 := pairCut s h eq 417 419 8454273 (by decide +kernel)
include s h eq in
private theorem c259 : Cut (present s) (2^419 ||| 2^429) 0 := pairCut s h eq 429 419 8454273 (by decide +kernel)
include s h eq in
private theorem c260 : Cut (present s) (2^419 ||| 2^427 ||| 2^450) 0 := manyCut s h eq {419,427,450} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c261 : Cut (present s) (2^419 ||| 2^459) 0 := pairCut s h eq 459 419 8454273 (by decide +kernel)
include s h eq in
private theorem c262 : Cut (present s) (2^419 ||| 2^427 ||| 2^462) 0 := manyCut s h eq {419,427,462} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c263 : Cut (present s) (2^419 ||| 2^465) 0 := pairCut s h eq 465 419 8454273 (by decide +kernel)
include s h eq in
private theorem c264 : Cut (present s) (2^427 ||| 2^468) 0 := pairCut s h eq 468 427 67376268 (by decide +kernel)
include s h eq in
private theorem c265 : Cut (present s) (2^427 ||| 2^474) 0 := pairCut s h eq 474 427 67376270 (by decide +kernel)
include s h eq in
private theorem c266 : Cut (present s) (2^419 ||| 2^489) 0 := pairCut s h eq 489 419 8454273 (by decide +kernel)
include s h eq in
private theorem c267 : Cut (present s) (2^419 ||| 2^498) 0 := pairCut s h eq 498 419 142611508 (by decide +kernel)
include s h eq in
private theorem c268 : Cut (present s) (2^419 ||| 2^507) 0 := pairCut s h eq 507 419 8454273 (by decide +kernel)
include s h eq in
private theorem c269 : Cut (present s) (2^419 ||| 2^510) 0 := pairCut s h eq 510 419 142617685 (by decide +kernel)
include s h eq in
private theorem c270 : Cut (present s) (2^419 ||| 2^513) 0 := pairCut s h eq 513 419 8454273 (by decide +kernel)
include s h eq in
private theorem c271 : Cut (present s) (2^419 ||| 2^552) 0 := pairCut s h eq 552 419 142611508 (by decide +kernel)
include s h eq in
private theorem c272 : Cut (present s) (2^427 ||| 2^594) 0 := pairCut s h eq 594 427 340137158 (by decide +kernel)
include s h eq in
private theorem c273 : Cut (present s) (2^419 ||| 2^427 ||| 2^648) 0 := manyCut s h eq {419,427,648} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c274 : Cut (present s) (2^427 ||| 2^678) 0 := pairCut s h eq 678 427 142611473 (by decide +kernel)
include s h eq in
private theorem c275 : Cut (present s) (2^419 ||| 2^427 ||| 2^696) 0 := manyCut s h eq {419,427,696} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c276 : Cut (present s) (2^464 ||| 2^1641) 0 := pairCut s h eq 1641 464 470947361 (by decide +kernel)
include s h eq in
private theorem c277 : Cut (present s) (2^464 ||| 2^1650) 0 := pairCut s h eq 1650 464 470947108 (by decide +kernel)
include s h eq in
private theorem c278 : Cut (present s) (2^405 ||| 2^427 ||| 2^464) 0 := manyCut s h eq {405,427,464} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c279 : Cut (present s) (2^417 ||| 2^427 ||| 2^464) 0 := manyCut s h eq {417,427,464} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c280 : Cut (present s) (2^427 ||| 2^459 ||| 2^464) 0 := manyCut s h eq {427,459,464} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c281 : Cut (present s) (2^427 ||| 2^489) 0 := pairCut s h eq 489 427 142611473 (by decide +kernel)
include s h eq in
private theorem c282 : Cut (present s) (2^427 ||| 2^552) 0 := pairCut s h eq 552 427 142612016 (by decide +kernel)
include s h eq in
private theorem c283 : Cut (present s) (2^554 ||| 2^851) 0 := pairCut s h eq 851 554 135271746 (by decide +kernel)
include s h eq in
private theorem c284 : Cut (present s) (2^417 ||| 2^554) 0 := pairCut s h eq 417 554 142612532 (by decide +kernel)
include s h eq in
private theorem c285 : Cut (present s) (2^429 ||| 2^554) 0 := pairCut s h eq 429 554 75502661 (by decide +kernel)
include s h eq in
private theorem c286 : Cut (present s) (2^459 ||| 2^554) 0 := pairCut s h eq 459 554 75504785 (by decide +kernel)
include s h eq in
private theorem c287 : Cut (present s) (2^427 ||| 2^462 ||| 2^554) 0 := manyCut s h eq {427,462,554} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c288 : Cut (present s) (2^465 ||| 2^554) 0 := pairCut s h eq 465 554 68164753 (by decide +kernel)
include s h eq in
private theorem c289 : Cut (present s) (2^468 ||| 2^554) 0 := pairCut s h eq 468 554 337386516 (by decide +kernel)
include s h eq in
private theorem c290 : Cut (present s) (2^474 ||| 2^554) 0 := pairCut s h eq 474 554 68164628 (by decide +kernel)
include s h eq in
private theorem c291 : Cut (present s) (2^489 ||| 2^554) 0 := pairCut s h eq 489 554 10485920 (by decide +kernel)
include s h eq in
private theorem c292 : Cut (present s) (2^498 ||| 2^554) 0 := pairCut s h eq 498 554 10485920 (by decide +kernel)
include s h eq in
private theorem c293 : Cut (present s) (2^507 ||| 2^554) 0 := pairCut s h eq 507 554 10485920 (by decide +kernel)
include s h eq in
private theorem c294 : Cut (present s) (2^510 ||| 2^554) 0 := pairCut s h eq 510 554 10485920 (by decide +kernel)
include s h eq in
private theorem c295 : Cut (present s) (2^513 ||| 2^554) 0 := pairCut s h eq 513 554 10485920 (by decide +kernel)
include s h eq in
private theorem c296 : Cut (present s) (2^552 ||| 2^554) 0 := pairCut s h eq 552 554 3145776 (by decide +kernel)
include s h eq in
private theorem c297 : Cut (present s) (2^554 ||| 2^594) 0 := pairCut s h eq 594 554 75502662 (by decide +kernel)
include s h eq in
private theorem c298 : Cut (present s) (2^554 ||| 2^648) 0 := pairCut s h eq 648 554 341316824 (by decide +kernel)
include s h eq in
private theorem c299 : Cut (present s) (2^554 ||| 2^678) 0 := pairCut s h eq 678 554 10485920 (by decide +kernel)
include s h eq in
private theorem c300 : Cut (present s) (2^554 ||| 2^696) 0 := pairCut s h eq 696 554 10485920 (by decide +kernel)
include s h eq in
private theorem c301 : Cut (present s) (2^554 ||| 2^1559) 0 := pairCut s h eq 1559 554 481302704 (by decide +kernel)
include s h eq in
private theorem c302 : Cut (present s) (2^405 ||| 2^1569) 0 := pairCut s h eq 1569 405 201332296 (by decide +kernel)
include s h eq in
private theorem c303 : Cut (present s) (2^405 ||| 2^1581) 0 := pairCut s h eq 1581 405 403117640 (by decide +kernel)
include s h eq in
private theorem c304 : Cut (present s) (2^405 ||| 2^1599) 0 := pairCut s h eq 1599 405 404035120 (by decide +kernel)
include s h eq in
private theorem c305 : Cut (present s) (2^405 ||| 2^1605) 0 := pairCut s h eq 1605 405 403117616 (by decide +kernel)
include s h eq in
private theorem c306 : Cut (present s) (2^405 ||| 2^1641) 0 := pairCut s h eq 1641 405 201332272 (by decide +kernel)
include s h eq in
private theorem c307 : Cut (present s) (2^405 ||| 2^1650) 0 := pairCut s h eq 1650 405 201332272 (by decide +kernel)
include s h eq in
private theorem c308 : Cut (present s) (2^405 ||| 2^1743) 0 := pairCut s h eq 1743 405 340072008 (by decide +kernel)
include s h eq in
private theorem c309 : Cut (present s) (2^405 ||| 2^1746) 0 := pairCut s h eq 1746 405 201332296 (by decide +kernel)
include s h eq in
private theorem c310 : Cut (present s) (2^405 ||| 2^833 ||| 2^1557) 0 := manyCut s h eq {405,833,1557} {0,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c311 : Cut (present s) (2^1557 ||| 2^1558) 0 := pairCut s h eq 1558 1557 201337976 (by decide +kernel)
include s h eq in
private theorem c312 : Cut (present s) (2^405 ||| 2^427 ||| 2^1557 ||| 2^1570) 0 := manyCut s h eq {405,427,1557,1570} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c313 : Cut (present s) (2^1557 ||| 2^1606) 0 := pairCut s h eq 1606 1557 303501847 (by decide +kernel)
include s h eq in
private theorem c314 : Cut (present s) (2^405 ||| 2^1642) 0 := pairCut s h eq 1642 405 469964336 (by decide +kernel)
include s h eq in
private theorem c315 : Cut (present s) (2^405 ||| 2^1747) 0 := pairCut s h eq 1747 405 474093128 (by decide +kernel)
include s h eq in
private theorem c316 : Cut (present s) (2^450 ||| 2^849) 0 := pairCut s h eq 849 450 67247122 (by decide +kernel)
include s h eq in
private theorem c317 : Cut (present s) (2^450 ||| 2^1569) 0 := pairCut s h eq 1569 450 470947400 (by decide +kernel)
include s h eq in
private theorem c318 : Cut (present s) (2^450 ||| 2^1641) 0 := pairCut s h eq 1641 450 470947361 (by decide +kernel)
include s h eq in
private theorem c319 : Cut (present s) (2^450 ||| 2^1746) 0 := pairCut s h eq 1746 450 404100680 (by decide +kernel)
include s h eq in
private theorem c320 : Cut (present s) (2^450 ||| 2^1642) 0 := pairCut s h eq 1642 450 470947361 (by decide +kernel)
include s h eq in
private theorem c321 : Cut (present s) (2^450 ||| 2^1747) 0 := pairCut s h eq 1747 450 404100680 (by decide +kernel)
include s h eq in
private theorem c322 : Cut (present s) (2^427 ||| 2^801 ||| 2^1557 ||| 2^1570) 0 := manyCut s h eq {427,801,1557,1570} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c323 : Cut (present s) (2^855 ||| 2^1570) 0 := pairCut s h eq 855 1570 503846180 (by decide +kernel)
include s h eq in
private theorem c324 : Cut (present s) (2^427 ||| 2^803 ||| 2^1557 ||| 2^1570) 0 := manyCut s h eq {427,803,1557,1570} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c325 : Cut (present s) (2^1570 ||| 2^1571) 0 := pairCut s h eq 1571 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c326 : Cut (present s) (2^450 ||| 2^1595) 0 := pairCut s h eq 1595 450 68164626 (by decide +kernel)
include s h eq in
private theorem c327 : Cut (present s) (2^554 ||| 2^1601) 0 := pairCut s h eq 1601 554 69213360 (by decide +kernel)
include s h eq in
private theorem c328 : Cut (present s) (2^450 ||| 2^1604) 0 := pairCut s h eq 1604 450 68163606 (by decide +kernel)
include s h eq in
private theorem c329 : Cut (present s) (2^1557 ||| 2^1607) 0 := pairCut s h eq 1607 1557 303501847 (by decide +kernel)
include s h eq in
private theorem c330 : Cut (present s) (2^1570 ||| 2^1613) 0 := pairCut s h eq 1613 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c331 : Cut (present s) (2^1570 ||| 2^1619) 0 := pairCut s h eq 1619 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c332 : Cut (present s) (2^1570 ||| 2^1625) 0 := pairCut s h eq 1625 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c333 : Cut (present s) (2^1570 ||| 2^1631) 0 := pairCut s h eq 1631 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c334 : Cut (present s) (2^1557 ||| 2^1570 ||| 2^1643) 0 := manyCut s h eq {1557,1570,1643} {0} {2} 0 (by decide +kernel)
include s h eq in
private theorem c335 : Cut (present s) (2^1570 ||| 2^1652) 0 := pairCut s h eq 1652 1570 167777332 (by decide +kernel)
include s h eq in
private theorem c336 : Cut (present s) (2^1570 ||| 2^1664) 0 := pairCut s h eq 1664 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c337 : Cut (present s) (2^1570 ||| 2^1667) 0 := pairCut s h eq 1667 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c338 : Cut (present s) (2^450 ||| 2^1745) 0 := pairCut s h eq 1745 450 75502665 (by decide +kernel)
include s h eq in
private theorem c339 : Cut (present s) (2^1557 ||| 2^1570 ||| 2^1748) 0 := manyCut s h eq {1557,1570,1748} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c340 : Cut (present s) (2^450 ||| 2^831 ||| 2^1790) 0 := manyCut s h eq {450,831,1790} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c341 : Cut (present s) (2^891 ||| 2^1790) 0 := pairCut s h eq 891 1790 374609185 (by decide +kernel)
include s h eq in
private theorem c342 : Cut (present s) (2^1011 ||| 2^1790) 0 := pairCut s h eq 1011 1790 5242960 (by decide +kernel)
include s h eq in
private theorem c343 : Cut (present s) (2^1032 ||| 2^1790) 0 := pairCut s h eq 1032 1790 5242960 (by decide +kernel)
include s h eq in
private theorem c344 : Cut (present s) (2^803 ||| 2^1570 ||| 2^1790) 0 := manyCut s h eq {803,1570,1790} {2,4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c345 : Cut (present s) (2^833 ||| 2^1790) 0 := pairCut s h eq 833 1790 201337898 (by decide +kernel)
include s h eq in
private theorem c346 : Cut (present s) (2^832 ||| 2^1790) 0 := pairCut s h eq 832 1790 473177248 (by decide +kernel)
include s h eq in
private theorem c347 : Cut (present s) (2^838 ||| 2^1790) 0 := pairCut s h eq 838 1790 341185826 (by decide +kernel)
include s h eq in
private theorem c348 : Cut (present s) (2^843 ||| 2^845) 0 := pairCut s h eq 845 843 201337958 (by decide +kernel)
include s h eq in
private theorem c349 : Cut (present s) (2^843 ||| 2^851) 0 := pairCut s h eq 851 843 83893314 (by decide +kernel)
include s h eq in
private theorem c350 : Cut (present s) (2^843 ||| 2^857) 0 := pairCut s h eq 857 843 287117597 (by decide +kernel)
include s h eq in
private theorem c351 : Cut (present s) (2^893 ||| 2^1790) 0 := pairCut s h eq 893 1790 422057249 (by decide +kernel)
include s h eq in
private theorem c352 : Cut (present s) (2^843 ||| 2^1013) 0 := pairCut s h eq 1013 843 340858193 (by decide +kernel)
include s h eq in
private theorem c353 : Cut (present s) (2^1034 ||| 2^1790) 0 := pairCut s h eq 1034 1790 5242960 (by decide +kernel)
include s h eq in
private theorem c354 : Cut (present s) (2^417 ||| 2^698) 0 := pairCut s h eq 417 698 71309513 (by decide +kernel)
include s h eq in
private theorem c355 : Cut (present s) (2^429 ||| 2^698) 0 := pairCut s h eq 429 698 71309513 (by decide +kernel)
include s h eq in
private theorem c356 : Cut (present s) (2^450 ||| 2^698) 0 := pairCut s h eq 450 698 75502610 (by decide +kernel)
include s h eq in
private theorem c357 : Cut (present s) (2^459 ||| 2^698) 0 := pairCut s h eq 459 698 75503817 (by decide +kernel)
include s h eq in
private theorem c358 : Cut (present s) (2^462 ||| 2^698) 0 := pairCut s h eq 462 698 142611474 (by decide +kernel)
include s h eq in
private theorem c359 : Cut (present s) (2^465 ||| 2^698) 0 := pairCut s h eq 465 698 71308307 (by decide +kernel)
include s h eq in
private theorem c360 : Cut (present s) (2^474 ||| 2^698) 0 := pairCut s h eq 474 698 75502614 (by decide +kernel)
include s h eq in
private theorem c361 : Cut (present s) (2^489 ||| 2^698) 0 := pairCut s h eq 489 698 10485920 (by decide +kernel)
include s h eq in
private theorem c362 : Cut (present s) (2^498 ||| 2^698) 0 := pairCut s h eq 498 698 10485920 (by decide +kernel)
include s h eq in
private theorem c363 : Cut (present s) (2^507 ||| 2^698) 0 := pairCut s h eq 507 698 10485920 (by decide +kernel)
include s h eq in
private theorem c364 : Cut (present s) (2^510 ||| 2^698) 0 := pairCut s h eq 510 698 10485920 (by decide +kernel)
include s h eq in
private theorem c365 : Cut (present s) (2^513 ||| 2^698) 0 := pairCut s h eq 513 698 10485920 (by decide +kernel)
include s h eq in
private theorem c366 : Cut (present s) (2^552 ||| 2^698) 0 := pairCut s h eq 552 698 10485920 (by decide +kernel)
include s h eq in
private theorem c367 : Cut (present s) (2^594 ||| 2^698) 0 := pairCut s h eq 594 698 12583104 (by decide +kernel)
include s h eq in
private theorem c368 : Cut (present s) (2^648 ||| 2^698) 0 := pairCut s h eq 648 698 4718664 (by decide +kernel)
include s h eq in
private theorem c369 : Cut (present s) (2^678 ||| 2^698) 0 := pairCut s h eq 678 698 6291552 (by decide +kernel)
include s h eq in
private theorem c370 : Cut (present s) (2^696 ||| 2^698) 0 := pairCut s h eq 696 698 4718664 (by decide +kernel)
include s h eq in
private theorem c371 : Cut (present s) (2^463 ||| 2^464) 0 := pairCut s h eq 464 463 68162706 (by decide +kernel)
include s h eq in
private theorem c372 : Cut (present s) (2^463 ||| 2^500) 0 := pairCut s h eq 500 463 75502884 (by decide +kernel)
include s h eq in
private theorem c373 : Cut (present s) (2^463 ||| 2^512) 0 := pairCut s h eq 512 463 142617685 (by decide +kernel)
include s h eq in
private theorem c374 : Cut (present s) (2^463 ||| 2^515) 0 := pairCut s h eq 515 463 75502661 (by decide +kernel)
include s h eq in
private theorem c375 : Cut (present s) (2^463 ||| 2^554) 0 := pairCut s h eq 554 463 68164752 (by decide +kernel)
include s h eq in
private theorem c376 : Cut (present s) (2^463 ||| 2^698) 0 := pairCut s h eq 698 463 75502597 (by decide +kernel)
include s h eq in
private theorem c377 : Cut (present s) (2^419 ||| 2^426 ||| 2^463) 0 := manyCut s h eq {419,426,463} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c378 : Cut (present s) (2^450 ||| 2^463) 0 := pairCut s h eq 450 463 68162706 (by decide +kernel)
include s h eq in
private theorem c379 : Cut (present s) (2^462 ||| 2^463) 0 := pairCut s h eq 462 463 68163730 (by decide +kernel)
include s h eq in
private theorem c380 : Cut (present s) (2^419 ||| 2^463 ||| 2^468) 0 := manyCut s h eq {419,463,468} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c381 : Cut (present s) (2^463 ||| 2^474) 0 := pairCut s h eq 474 463 68162714 (by decide +kernel)
include s h eq in
private theorem c382 : Cut (present s) (2^419 ||| 2^463 ||| 2^594) 0 := manyCut s h eq {419,463,594} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c383 : Cut (present s) (2^463 ||| 2^648) 0 := pairCut s h eq 648 463 341316824 (by decide +kernel)
include s h eq in
private theorem c384 : Cut (present s) (2^419 ||| 2^463 ||| 2^678) 0 := manyCut s h eq {419,463,678} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c385 : Cut (present s) (2^463 ||| 2^696) 0 := pairCut s h eq 696 463 142611461 (by decide +kernel)
include s h eq in
private theorem c386 : Cut (present s) (2^405 ||| 2^428 ||| 2^463) 0 := manyCut s h eq {405,428,463} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c387 : Cut (present s) (2^417 ||| 2^428 ||| 2^463) 0 := manyCut s h eq {417,428,463} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c388 : Cut (present s) (2^428 ||| 2^459 ||| 2^463) 0 := manyCut s h eq {428,459,463} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c389 : Cut (present s) (2^463 ||| 2^507) 0 := pairCut s h eq 507 463 142611461 (by decide +kernel)
include s h eq in
private theorem c390 : Cut (present s) (2^680 ||| 2^803) 0 := pairCut s h eq 803 680 71310658 (by decide +kernel)
include s h eq in
private theorem c391 : Cut (present s) (2^680 ||| 2^833) 0 := pairCut s h eq 833 680 69212354 (by decide +kernel)
include s h eq in
private theorem c392 : Cut (present s) (2^680 ||| 2^845) 0 := pairCut s h eq 845 680 341973186 (by decide +kernel)
include s h eq in
private theorem c393 : Cut (present s) (2^680 ||| 2^851) 0 := pairCut s h eq 851 680 67247426 (by decide +kernel)
include s h eq in
private theorem c394 : Cut (present s) (2^680 ||| 2^857) 0 := pairCut s h eq 857 680 69211404 (by decide +kernel)
include s h eq in
private theorem c395 : Cut (present s) (2^680 ||| 2^893) 0 := pairCut s h eq 893 680 69212242 (by decide +kernel)
include s h eq in
private theorem c396 : Cut (present s) (2^680 ||| 2^938) 0 := pairCut s h eq 938 680 69212227 (by decide +kernel)
include s h eq in
private theorem c397 : Cut (present s) (2^680 ||| 2^1013) 0 := pairCut s h eq 1013 680 71308514 (by decide +kernel)
include s h eq in
private theorem c398 : Cut (present s) (2^680 ||| 2^1034) 0 := pairCut s h eq 1034 680 71310658 (by decide +kernel)
include s h eq in
private theorem c399 : Cut (present s) (2^419 ||| 2^499) 0 := pairCut s h eq 419 499 75503668 (by decide +kernel)
include s h eq in
private theorem c400 : Cut (present s) (2^428 ||| 2^499) 0 := pairCut s h eq 428 499 67378308 (by decide +kernel)
include s h eq in
private theorem c401 : Cut (present s) (2^499 ||| 2^500) 0 := pairCut s h eq 500 499 2359332 (by decide +kernel)
include s h eq in
private theorem c402 : Cut (present s) (2^499 ||| 2^512) 0 := pairCut s h eq 512 499 10485920 (by decide +kernel)
include s h eq in
private theorem c403 : Cut (present s) (2^499 ||| 2^515) 0 := pairCut s h eq 515 499 10485920 (by decide +kernel)
include s h eq in
private theorem c404 : Cut (present s) (2^499 ||| 2^554) 0 := pairCut s h eq 554 499 10485920 (by decide +kernel)
include s h eq in
private theorem c405 : Cut (present s) (2^499 ||| 2^698) 0 := pairCut s h eq 698 499 10485920 (by decide +kernel)
include s h eq in
private theorem c406 : Cut (present s) (2^405 ||| 2^499) 0 := pairCut s h eq 405 499 75504773 (by decide +kernel)
include s h eq in
private theorem c407 : Cut (present s) (2^417 ||| 2^499) 0 := pairCut s h eq 417 499 142612532 (by decide +kernel)
include s h eq in
private theorem c408 : Cut (present s) (2^499 ||| 2^1582) 0 := pairCut s h eq 1582 499 134485576 (by decide +kernel)
include s h eq in
private theorem c409 : Cut (present s) (2^426 ||| 2^464 ||| 2^499) 0 := manyCut s h eq {426,464,499} {1} {0} 0 (by decide +kernel)
include s h eq in
private theorem c410 : Cut (present s) (2^489 ||| 2^499) 0 := pairCut s h eq 489 499 10485920 (by decide +kernel)
include s h eq in
private theorem c411 : Cut (present s) (2^499 ||| 2^552) 0 := pairCut s h eq 552 499 10485920 (by decide +kernel)
include s h eq in
private theorem c412 : Cut (present s) (2^499 ||| 2^594) 0 := pairCut s h eq 594 499 340137158 (by decide +kernel)
include s h eq in
private theorem c413 : Cut (present s) (2^499 ||| 2^678) 0 := pairCut s h eq 678 499 10485920 (by decide +kernel)
include s h eq in
private theorem c414 : Cut (present s) (2^459 ||| 2^801) 0 := pairCut s h eq 801 459 201332034 (by decide +kernel)
include s h eq in
private theorem c415 : Cut (present s) (2^459 ||| 2^831) 0 := pairCut s h eq 831 459 404034852 (by decide +kernel)
include s h eq in
private theorem c416 : Cut (present s) (2^459 ||| 2^849) 0 := pairCut s h eq 849 459 404297026 (by decide +kernel)
include s h eq in
private theorem c417 : Cut (present s) (2^459 ||| 2^855) 0 := pairCut s h eq 855 459 404034852 (by decide +kernel)
include s h eq in
private theorem c418 : Cut (present s) (2^459 ||| 2^891) 0 := pairCut s h eq 891 459 201332004 (by decide +kernel)
include s h eq in
private theorem c419 : Cut (present s) (2^459 ||| 2^936) 0 := pairCut s h eq 936 459 201332004 (by decide +kernel)
include s h eq in
private theorem c420 : Cut (present s) (2^459 ||| 2^1011) 0 := pairCut s h eq 1011 459 340858178 (by decide +kernel)
include s h eq in
private theorem c421 : Cut (present s) (2^459 ||| 2^1032) 0 := pairCut s h eq 1032 459 201332034 (by decide +kernel)
include s h eq in
private theorem c422 : Cut (present s) (2^459 ||| 2^464 ||| 2^803 ||| 2^843) 0 := manyCut s h eq {459,464,803,843} {2,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c423 : Cut (present s) (2^459 ||| 2^833) 0 := pairCut s h eq 833 459 75502884 (by decide +kernel)
include s h eq in
private theorem c424 : Cut (present s) (2^459 ||| 2^893) 0 := pairCut s h eq 893 459 470357284 (by decide +kernel)
include s h eq in
private theorem c425 : Cut (present s) (2^459 ||| 2^938) 0 := pairCut s h eq 938 459 472913188 (by decide +kernel)
include s h eq in
private theorem c426 : Cut (present s) (2^459 ||| 2^1034) 0 := pairCut s h eq 1034 459 474486082 (by decide +kernel)
include s h eq in
private theorem c427 : Cut (present s) (2^468 ||| 2^801) 0 := pairCut s h eq 801 468 470553922 (by decide +kernel)
include s h eq in
private theorem c428 : Cut (present s) (2^468 ||| 2^849) 0 := pairCut s h eq 849 468 404493634 (by decide +kernel)
include s h eq in
private theorem c429 : Cut (present s) (2^468 ||| 2^855) 0 := pairCut s h eq 855 468 67377180 (by decide +kernel)
include s h eq in
private theorem c430 : Cut (present s) (2^468 ||| 2^891) 0 := pairCut s h eq 891 468 470553889 (by decide +kernel)
include s h eq in
private theorem c431 : Cut (present s) (2^468 ||| 2^1032) 0 := pairCut s h eq 1032 468 404493634 (by decide +kernel)
include s h eq in
private theorem c432 : Cut (present s) (2^468 ||| 2^893) 0 := pairCut s h eq 893 468 470553889 (by decide +kernel)
include s h eq in
private theorem c433 : Cut (present s) (2^468 ||| 2^1034) 0 := pairCut s h eq 1034 468 404493634 (by decide +kernel)
include s h eq in
private theorem c434 : Cut (present s) (2^464 ||| 2^803 ||| 2^843 ||| 2^1569) 0 := manyCut s h eq {464,803,843,1569} {2,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c435 : Cut (present s) (2^468 ||| 2^1581) 0 := pairCut s h eq 1581 468 67640332 (by decide +kernel)
include s h eq in
private theorem c436 : Cut (present s) (2^803 ||| 2^1605) 0 := pairCut s h eq 1605 803 486676016 (by decide +kernel)
include s h eq in
private theorem c437 : Cut (present s) (2^468 ||| 2^1743) 0 := pairCut s h eq 1743 468 134485569 (by decide +kernel)
include s h eq in
private theorem c438 : Cut (present s) (2^843 ||| 2^1746) 0 := pairCut s h eq 1746 843 83891778 (by decide +kernel)
include s h eq in
private theorem c439 : Cut (present s) (2^464 ||| 2^803 ||| 2^843 ||| 2^1570) 0 := manyCut s h eq {464,803,843,1570} {2,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c440 : Cut (present s) (2^790 ||| 2^803) 0 := pairCut s h eq 790 803 16908546 (by decide +kernel)
include s h eq in
private theorem c441 : Cut (present s) (2^802 ||| 2^803) 0 := pairCut s h eq 802 803 16908546 (by decide +kernel)
include s h eq in
private theorem c442 : Cut (present s) (2^468 ||| 2^808) 0 := pairCut s h eq 808 468 67378188 (by decide +kernel)
include s h eq in
private theorem c443 : Cut (present s) (2^803 ||| 2^814) 0 := pairCut s h eq 814 803 16908546 (by decide +kernel)
include s h eq in
private theorem c444 : Cut (present s) (2^803 ||| 2^826) 0 := pairCut s h eq 826 803 16908546 (by decide +kernel)
include s h eq in
private theorem c445 : Cut (present s) (2^499 ||| 2^832) 0 := pairCut s h eq 832 499 69213348 (by decide +kernel)
include s h eq in
private theorem c446 : Cut (present s) (2^803 ||| 2^838) 0 := pairCut s h eq 838 803 16908546 (by decide +kernel)
include s h eq in
private theorem c447 : Cut (present s) (2^843 ||| 2^844) 0 := pairCut s h eq 844 843 201337958 (by decide +kernel)
include s h eq in
private theorem c448 : Cut (present s) (2^803 ||| 2^847) 0 := pairCut s h eq 847 803 16908546 (by decide +kernel)
include s h eq in
private theorem c449 : Cut (present s) (2^803 ||| 2^850) 0 := pairCut s h eq 850 803 16908546 (by decide +kernel)
include s h eq in
private theorem c450 : Cut (present s) (2^468 ||| 2^853) 0 := pairCut s h eq 853 468 67377180 (by decide +kernel)
include s h eq in
private theorem c451 : Cut (present s) (2^843 ||| 2^856) 0 := pairCut s h eq 856 843 287117597 (by decide +kernel)
include s h eq in
private theorem c452 : Cut (present s) (2^803 ||| 2^862) 0 := pairCut s h eq 862 803 16908546 (by decide +kernel)
include s h eq in
private theorem c453 : Cut (present s) (2^803 ||| 2^843 ||| 2^892) 0 := manyCut s h eq {803,843,892} {0} {1} 0 (by decide +kernel)
include s h eq in
private theorem c454 : Cut (present s) (2^803 ||| 2^895) 0 := pairCut s h eq 895 803 16908546 (by decide +kernel)
include s h eq in
private theorem c455 : Cut (present s) (2^803 ||| 2^898) 0 := pairCut s h eq 898 803 16908546 (by decide +kernel)
include s h eq in
private theorem c456 : Cut (present s) (2^803 ||| 2^937) 0 := pairCut s h eq 937 803 151000116 (by decide +kernel)
include s h eq in
private theorem c457 : Cut (present s) (2^468 ||| 2^1012) 0 := pairCut s h eq 1012 468 75502659 (by decide +kernel)
include s h eq in
private theorem c458 : Cut (present s) (2^803 ||| 2^843 ||| 2^1033) 0 := manyCut s h eq {803,843,1033} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c459 : Cut (present s) (2^468 ||| 2^1021 ||| 2^1599) 0 := manyCut s h eq {468,1021,1599} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c460 : Cut (present s) (2^1021 ||| 2^1600) 0 := pairCut s h eq 1600 1021 201337898 (by decide +kernel)
include s h eq in
private theorem c461 : Cut (present s) (2^1021 ||| 2^1747) 0 := pairCut s h eq 1747 1021 4456516 (by decide +kernel)
include s h eq in
private theorem c462 : Cut (present s) (2^419 ||| 2^511) 0 := pairCut s h eq 419 511 75508821 (by decide +kernel)
include s h eq in
private theorem c463 : Cut (present s) (2^428 ||| 2^511) 0 := pairCut s h eq 428 511 75508821 (by decide +kernel)
include s h eq in
private theorem c464 : Cut (present s) (2^464 ||| 2^511) 0 := pairCut s h eq 464 511 75508821 (by decide +kernel)
include s h eq in
private theorem c465 : Cut (present s) (2^500 ||| 2^511) 0 := pairCut s h eq 500 511 10485920 (by decide +kernel)
include s h eq in
private theorem c466 : Cut (present s) (2^511 ||| 2^512) 0 := pairCut s h eq 512 511 10485920 (by decide +kernel)
include s h eq in
private theorem c467 : Cut (present s) (2^511 ||| 2^515) 0 := pairCut s h eq 515 511 10485920 (by decide +kernel)
include s h eq in
private theorem c468 : Cut (present s) (2^511 ||| 2^554) 0 := pairCut s h eq 554 511 10485920 (by decide +kernel)
include s h eq in
private theorem c469 : Cut (present s) (2^511 ||| 2^698) 0 := pairCut s h eq 698 511 10485920 (by decide +kernel)
include s h eq in
private theorem c470 : Cut (present s) (2^419 ||| 2^514) 0 := pairCut s h eq 419 514 8454273 (by decide +kernel)
include s h eq in
private theorem c471 : Cut (present s) (2^428 ||| 2^514) 0 := pairCut s h eq 428 514 75503697 (by decide +kernel)
include s h eq in
private theorem c472 : Cut (present s) (2^464 ||| 2^514) 0 := pairCut s h eq 464 514 75503685 (by decide +kernel)
include s h eq in
private theorem c473 : Cut (present s) (2^500 ||| 2^514) 0 := pairCut s h eq 500 514 10485920 (by decide +kernel)
include s h eq in
private theorem c474 : Cut (present s) (2^512 ||| 2^514) 0 := pairCut s h eq 512 514 10485920 (by decide +kernel)
include s h eq in
private theorem c475 : Cut (present s) (2^514 ||| 2^515) 0 := pairCut s h eq 515 514 271257643 (by decide +kernel)
include s h eq in
private theorem c476 : Cut (present s) (2^514 ||| 2^554) 0 := pairCut s h eq 554 514 10485920 (by decide +kernel)
include s h eq in
private theorem c477 : Cut (present s) (2^514 ||| 2^698) 0 := pairCut s h eq 698 514 10485920 (by decide +kernel)
include s h eq in
private theorem c478 : Cut (present s) (2^419 ||| 2^553) 0 := pairCut s h eq 419 553 75503668 (by decide +kernel)
include s h eq in
private theorem c479 : Cut (present s) (2^428 ||| 2^553) 0 := pairCut s h eq 428 553 75504176 (by decide +kernel)
include s h eq in
private theorem c480 : Cut (present s) (2^464 ||| 2^553) 0 := pairCut s h eq 464 553 68164752 (by decide +kernel)
include s h eq in
private theorem c481 : Cut (present s) (2^500 ||| 2^553) 0 := pairCut s h eq 500 553 10485920 (by decide +kernel)
include s h eq in
private theorem c482 : Cut (present s) (2^512 ||| 2^553) 0 := pairCut s h eq 512 553 10485920 (by decide +kernel)
include s h eq in
private theorem c483 : Cut (present s) (2^515 ||| 2^553) 0 := pairCut s h eq 515 553 10485920 (by decide +kernel)
include s h eq in
private theorem c484 : Cut (present s) (2^553 ||| 2^554) 0 := pairCut s h eq 554 553 3145776 (by decide +kernel)
include s h eq in
private theorem c485 : Cut (present s) (2^553 ||| 2^698) 0 := pairCut s h eq 698 553 10485920 (by decide +kernel)
include s h eq in
private theorem c486 : Cut (present s) (2^419 ||| 2^679) 0 := pairCut s h eq 419 679 71309507 (by decide +kernel)
include s h eq in
private theorem c487 : Cut (present s) (2^428 ||| 2^679) 0 := pairCut s h eq 428 679 75502604 (by decide +kernel)
include s h eq in
private theorem c488 : Cut (present s) (2^500 ||| 2^679) 0 := pairCut s h eq 500 679 10485920 (by decide +kernel)
include s h eq in
private theorem c489 : Cut (present s) (2^512 ||| 2^679) 0 := pairCut s h eq 512 679 10485920 (by decide +kernel)
include s h eq in
private theorem c490 : Cut (present s) (2^515 ||| 2^679) 0 := pairCut s h eq 515 679 10485920 (by decide +kernel)
include s h eq in
private theorem c491 : Cut (present s) (2^554 ||| 2^679) 0 := pairCut s h eq 554 679 10485920 (by decide +kernel)
include s h eq in
private theorem c492 : Cut (present s) (2^679 ||| 2^698) 0 := pairCut s h eq 698 679 6291552 (by decide +kernel)
include s h eq in
private theorem c493 : Cut (present s) (2^405 ||| 2^679) 0 := pairCut s h eq 405 679 75503811 (by decide +kernel)
include s h eq in
private theorem c494 : Cut (present s) (2^417 ||| 2^679) 0 := pairCut s h eq 417 679 71309507 (by decide +kernel)
include s h eq in
private theorem c495 : Cut (present s) (2^426 ||| 2^679) 0 := pairCut s h eq 426 679 142611468 (by decide +kernel)
include s h eq in
private theorem c496 : Cut (present s) (2^679 ||| 2^843) 0 := pairCut s h eq 843 679 341973186 (by decide +kernel)
include s h eq in
private theorem c497 : Cut (present s) (2^468 ||| 2^679) 0 := pairCut s h eq 468 679 75502604 (by decide +kernel)
include s h eq in
private theorem c498 : Cut (present s) (2^489 ||| 2^679) 0 := pairCut s h eq 489 679 10485920 (by decide +kernel)
include s h eq in
private theorem c499 : Cut (present s) (2^552 ||| 2^679) 0 := pairCut s h eq 552 679 10485920 (by decide +kernel)
include s h eq in
private theorem c500 : Cut (present s) (2^594 ||| 2^679) 0 := pairCut s h eq 594 679 4325442 (by decide +kernel)
include s h eq in
private theorem c501 : Cut (present s) (2^678 ||| 2^679) 0 := pairCut s h eq 678 679 4325442 (by decide +kernel)
include s h eq in
private theorem c502 : Cut (present s) (2^419 ||| 2^697) 0 := pairCut s h eq 419 697 71309513 (by decide +kernel)
include s h eq in
private theorem c503 : Cut (present s) (2^464 ||| 2^697) 0 := pairCut s h eq 464 697 75502610 (by decide +kernel)
include s h eq in
private theorem c504 : Cut (present s) (2^500 ||| 2^697) 0 := pairCut s h eq 500 697 10485920 (by decide +kernel)
include s h eq in
private theorem c505 : Cut (present s) (2^512 ||| 2^697) 0 := pairCut s h eq 512 697 10485920 (by decide +kernel)
include s h eq in
private theorem c506 : Cut (present s) (2^515 ||| 2^697) 0 := pairCut s h eq 515 697 10485920 (by decide +kernel)
include s h eq in
private theorem c507 : Cut (present s) (2^554 ||| 2^697) 0 := pairCut s h eq 554 697 10485920 (by decide +kernel)
include s h eq in
private theorem c508 : Cut (present s) (2^697 ||| 2^698) 0 := pairCut s h eq 698 697 4718664 (by decide +kernel)
include s h eq in
private theorem c509 : Cut (present s) (2^697 ||| 2^1558) 0 := pairCut s h eq 1558 697 342366408 (by decide +kernel)
include s h eq in
private theorem c510 : Cut (present s) (2^697 ||| 2^1570) 0 := pairCut s h eq 1570 697 71310920 (by decide +kernel)
include s h eq in
private theorem c511 : Cut (present s) (2^697 ||| 2^1642) 0 := pairCut s h eq 1642 697 69212236 (by decide +kernel)
include s h eq in
private theorem c512 : Cut (present s) (2^697 ||| 2^1747) 0 := pairCut s h eq 1747 697 71310920 (by decide +kernel)
include s h eq in
private theorem c513 : Cut (present s) (2^680 ||| 2^1790) 0 := propagate (add 1037 (c102 s h eq) (add 917 (c77 s h eq) (add 809 (c61 s h eq) (add 941 (c84 s h eq) (add 827 (c64 s h eq) (add 848 (c67 s h eq) (add 2387 (c172 s h eq) (add 854 (c69 s h eq) (add 2393 (c173 s h eq) (add 989 (c93 s h eq) (add 1034 (c353 s h eq) (add 893 (c351 s h eq) (add 833 (c345 s h eq) (add 845 (c392 s h eq) (add 851 (c393 s h eq) (add 857 (c394 s h eq) (add 938 (c396 s h eq) (add 1013 (c397 s h eq) (add 803 (c5 s h) (add 0 (c390 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c514 : Cut (present s) (2^419 ||| 2^463 ||| 2^1747) 0 := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 552 (c271 s h eq) (add 513 (c270 s h eq) (add 510 (c269 s h eq) (add 507 (c268 s h eq) (add 498 (c267 s h eq) (add 489 (c266 s h eq) (add 465 (c263 s h eq) (add 459 (c261 s h eq) (add 429 (c259 s h eq) (add 417 (c258 s h eq) (add 450 (c321 s h eq) (add 405 (c315 s h eq) (add 426 (c377 s h eq) (add 462 (c379 s h eq) (add 468 (c380 s h eq) (add 474 (c381 s h eq) (add 594 (c382 s h eq) (add 648 (c383 s h eq) (add 678 (c384 s h eq) (add 696 (c385 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c515 : Cut (present s) (2^419 ||| 2^1747) 0 := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 697 (c512 s h eq) (add 450 (c321 s h eq) (add 405 (c315 s h eq) (add 418 (c174 s h eq) (add 417 (c258 s h eq) (add 429 (c259 s h eq) (add 459 (c261 s h eq) (add 465 (c263 s h eq) (add 489 (c266 s h eq) (add 498 (c267 s h eq) (add 507 (c268 s h eq) (add 510 (c269 s h eq) (add 513 (c270 s h eq) (add 552 (c271 s h eq) (add 499 (c399 s h eq) (add 511 (c462 s h eq) (add 514 (c470 s h eq) (add 553 (c478 s h eq) (add 679 (c486 s h eq) (add 463 (c514 s h eq) (add 427 (c1 s h) (add 426 (c250 s h eq) (add 462 (c262 s h eq) (add 468 (c264 s h eq) (add 474 (c265 s h eq) (add 594 (c272 s h eq) (add 648 (c273 s h eq) (add 678 (c274 s h eq) (add 696 (c275 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c516 : Cut (present s) (2^418 ||| 2^428 ||| 2^1747) 0 := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 678 (c203 s h eq) (add 594 (c201 s h eq) (add 552 (c200 s h eq) (add 513 (c199 s h eq) (add 510 (c198 s h eq) (add 498 (c196 s h eq) (add 489 (c195 s h eq) (add 474 (c194 s h eq) (add 468 (c193 s h eq) (add 465 (c192 s h eq) (add 429 (c188 s h eq) (add 426 (c187 s h eq) (add 450 (c321 s h eq) (add 405 (c315 s h eq) (add 417 (c181 s h eq) (add 459 (c190 s h eq) (add 507 (c197 s h eq) (add 648 (c202 s h eq) (add 696 (c204 s h eq) (add 462 (c191 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c517 : Cut (present s) (2^428 ||| 2^1747) 0 := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 697 (c512 s h eq) (add 450 (c321 s h eq) (add 405 (c315 s h eq) (add 426 (c187 s h eq) (add 429 (c188 s h eq) (add 465 (c192 s h eq) (add 468 (c193 s h eq) (add 474 (c194 s h eq) (add 489 (c195 s h eq) (add 498 (c196 s h eq) (add 510 (c198 s h eq) (add 513 (c199 s h eq) (add 552 (c200 s h eq) (add 594 (c201 s h eq) (add 678 (c203 s h eq) (add 427 (c235 s h eq) (add 499 (c400 s h eq) (add 511 (c463 s h eq) (add 514 (c471 s h eq) (add 553 (c479 s h eq) (add 679 (c487 s h eq) (add 418 (c516 s h eq) (add 463 (c1 s h) (add 462 (c379 s h eq) (add 648 (c383 s h eq) (add 696 (c385 s h eq) (add 417 (c387 s h eq) (add 459 (c388 s h eq) (add 507 (c389 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c518 : Cut (present s) (2^418 ||| 2^464 ||| 2^1747) (2^468 ||| 2^459) := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 696 (c234 s h eq) (add 648 (c232 s h eq) (add 513 (c229 s h eq) (add 510 (c228 s h eq) (add 507 (c227 s h eq) (add 498 (c226 s h eq) (add 474 (c224 s h eq) (add 465 (c222 s h eq) (add 462 (c221 s h eq) (add 429 (c219 s h eq) (add 450 (c321 s h eq) (add 405 (c315 s h eq) (add 417 (c181 s h eq) (add 489 (c225 s h eq) (add 552 (c230 s h eq) (add 678 (c233 s h eq) (add 426 (c218 s h eq) (add 594 (c231 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c519 : Cut (present s) (2^679 ||| 2^1747) (2^696 ||| 2^648 ||| 2^513 ||| 2^510 ||| 2^507 ||| 2^498 ||| 2^474 ||| 2^468 ||| 2^465 ||| 2^462 ||| 2^459 ||| 2^429) := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 450 (c321 s h eq) (add 405 (c315 s h eq) (add 417 (c494 s h eq) (add 426 (c495 s h eq) (add 489 (c498 s h eq) (add 552 (c499 s h eq) (add 594 (c500 s h eq) (add 678 (c501 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c520 : Cut (present s) (2^427 ||| 2^464 ||| 2^1747) (2^468 ||| 2^459) := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 696 (c234 s h eq) (add 648 (c232 s h eq) (add 513 (c229 s h eq) (add 510 (c228 s h eq) (add 507 (c227 s h eq) (add 498 (c226 s h eq) (add 474 (c224 s h eq) (add 465 (c222 s h eq) (add 462 (c221 s h eq) (add 429 (c219 s h eq) (add 450 (c321 s h eq) (add 405 (c315 s h eq) (add 426 (c250 s h eq) (add 594 (c272 s h eq) (add 678 (c274 s h eq) (add 489 (c281 s h eq) (add 552 (c282 s h eq) (add 417 (c279 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c521 : Cut (present s) (2^464 ||| 2^1747 ||| 2^1790) (2^843) := propagate (add 1035 (c100 s h eq) (add 915 (c75 s h eq) (add 807 (c60 s h eq) (add 939 (c82 s h eq) (add 825 (c63 s h eq) (add 846 (c66 s h eq) (add 852 (c68 s h eq) (add 987 (c91 s h eq) (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 697 (c512 s h eq) (add 450 (c321 s h eq) (add 405 (c315 s h eq) (add 1032 (c343 s h eq) (add 1011 (c342 s h eq) (add 891 (c341 s h eq) (add 831 (c205 s h eq) (add 849 (c206 s h eq) (add 855 (c207 s h eq) (add 936 (c208 s h eq) (add 429 (c219 s h eq) (add 462 (c221 s h eq) (add 465 (c222 s h eq) (add 474 (c224 s h eq) (add 498 (c226 s h eq) (add 507 (c227 s h eq) (add 510 (c228 s h eq) (add 513 (c229 s h eq) (add 648 (c232 s h eq) (add 696 (c234 s h eq) (add 463 (c371 s h eq) (add 511 (c464 s h eq) (add 514 (c472 s h eq) (add 553 (c480 s h eq) (add 801 (c3 s h) (add 459 (c414 s h eq) (add 468 (c427 s h eq) (add 418 (c518 s h eq) (add 679 (c519 s h eq) (add 427 (c520 s h eq) (add 499 (c1 s h) (add 417 (c407 s h eq) (add 489 (c410 s h eq) (add 552 (c411 s h eq) (add 594 (c412 s h eq) (add 678 (c413 s h eq) (add 426 (c409 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c522 : Cut (present s) (2^500) (2^697) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 418 (c175 s h eq) (add 427 (c236 s h eq) (add 463 (c372 s h eq) (add 499 (c401 s h eq) (add 511 (c465 s h eq) (add 514 (c473 s h eq) (add 553 (c481 s h eq) (add 679 (c488 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c523 : Cut (present s) (2^512) (2^697) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 418 (c176 s h eq) (add 427 (c237 s h eq) (add 463 (c373 s h eq) (add 499 (c402 s h eq) (add 511 (c466 s h eq) (add 514 (c474 s h eq) (add 553 (c482 s h eq) (add 679 (c489 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c524 : Cut (present s) (2^515) (2^697) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 418 (c177 s h eq) (add 427 (c238 s h eq) (add 463 (c374 s h eq) (add 499 (c403 s h eq) (add 511 (c467 s h eq) (add 514 (c475 s h eq) (add 553 (c483 s h eq) (add 679 (c490 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c525 : Cut (present s) (2^554 ||| 2^1747) 0 := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 697 (c512 s h eq) (add 450 (c321 s h eq) (add 405 (c315 s h eq) (add 418 (c178 s h eq) (add 417 (c284 s h eq) (add 429 (c285 s h eq) (add 459 (c286 s h eq) (add 465 (c288 s h eq) (add 468 (c289 s h eq) (add 474 (c290 s h eq) (add 489 (c291 s h eq) (add 498 (c292 s h eq) (add 507 (c293 s h eq) (add 510 (c294 s h eq) (add 513 (c295 s h eq) (add 552 (c296 s h eq) (add 594 (c297 s h eq) (add 648 (c298 s h eq) (add 678 (c299 s h eq) (add 696 (c300 s h eq) (add 463 (c375 s h eq) (add 499 (c404 s h eq) (add 511 (c468 s h eq) (add 514 (c476 s h eq) (add 553 (c484 s h eq) (add 679 (c491 s h eq) (add 427 (c1 s h) (add 426 (c250 s h eq) (add 462 (c287 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c526 : Cut (present s) (2^698 ||| 2^1747) 0 := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 697 (c512 s h eq) (add 450 (c321 s h eq) (add 405 (c315 s h eq) (add 418 (c179 s h eq) (add 417 (c354 s h eq) (add 429 (c355 s h eq) (add 459 (c357 s h eq) (add 462 (c358 s h eq) (add 465 (c359 s h eq) (add 474 (c360 s h eq) (add 489 (c361 s h eq) (add 498 (c362 s h eq) (add 507 (c363 s h eq) (add 510 (c364 s h eq) (add 513 (c365 s h eq) (add 552 (c366 s h eq) (add 594 (c367 s h eq) (add 648 (c368 s h eq) (add 678 (c369 s h eq) (add 696 (c370 s h eq) (add 463 (c376 s h eq) (add 499 (c405 s h eq) (add 511 (c469 s h eq) (add 514 (c477 s h eq) (add 553 (c485 s h eq) (add 679 (c492 s h eq) (add 427 (c1 s h) (add 426 (c250 s h eq) (add 468 (c264 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c527 : Cut (present s) (2^427 ||| 2^464 ||| 2^1747) (2^459) := propagate (add 468 (c264 s h eq) (add 0 (c520 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c528 : Cut (present s) (2^418 ||| 2^464 ||| 2^1747) (2^459) := propagate (add 468 (c223 s h eq) (add 0 (c518 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c529 : Cut (present s) (2^1747 ||| 2^1790) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 560 (c35 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 1037 (c102 s h eq) (add 917 (c77 s h eq) (add 809 (c61 s h eq) (add 941 (c84 s h eq) (add 827 (c64 s h eq) (add 848 (c67 s h eq) (add 2387 (c172 s h eq) (add 854 (c69 s h eq) (add 2393 (c173 s h eq) (add 989 (c93 s h eq) (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 559 (c34 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 901 (c73 s h eq) (add 904 (c74 s h eq) (add 1036 (c101 s h eq) (add 1039 (c103 s h eq) (add 1042 (c104 s h eq) (add 916 (c76 s h eq) (add 1045 (c105 s h eq) (add 919 (c78 s h eq) (add 922 (c79 s h eq) (add 925 (c80 s h eq) (add 928 (c81 s h eq) (add 1060 (c106 s h eq) (add 2350 (c170 s h eq) (add 811 (c62 s h eq) (add 940 (c83 s h eq) (add 1327 (c114 s h eq) (add 943 (c85 s h eq) (add 946 (c86 s h eq) (add 949 (c87 s h eq) (add 1282 (c112 s h eq) (add 952 (c88 s h eq) (add 1081 (c107 s h eq) (add 1084 (c108 s h eq) (add 835 (c65 s h eq) (add 2374 (c171 s h eq) (add 970 (c89 s h eq) (add 976 (c90 s h eq) (add 1105 (c109 s h eq) (add 1108 (c110 s h eq) (add 859 (c70 s h eq) (add 988 (c92 s h eq) (add 991 (c94 s h eq) (add 994 (c95 s h eq) (add 997 (c96 s h eq) (add 1000 (c97 s h eq) (add 874 (c71 s h eq) (add 880 (c72 s h eq) (add 1015 (c98 s h eq) (add 1018 (c99 s h eq) (add 680 (c513 s h eq) (add 1034 (c353 s h eq) (add 893 (c351 s h eq) (add 838 (c347 s h eq) (add 832 (c346 s h eq) (add 833 (c345 s h eq) (add 405 (c315 s h eq) (add 450 (c321 s h eq) (add 1021 (c461 s h eq) (add 697 (c512 s h eq) (add 419 (c515 s h eq) (add 428 (c517 s h eq) (add 500 (c522 s h eq) (add 512 (c523 s h eq) (add 515 (c524 s h eq) (add 554 (c525 s h eq) (add 698 (c526 s h eq) (add 464 (c2 s h) (add 851 (c211 s h eq) (add 857 (c212 s h eq) (add 938 (c213 s h eq) (add 1013 (c214 s h eq) (add 429 (c219 s h eq) (add 462 (c221 s h eq) (add 465 (c222 s h eq) (add 474 (c224 s h eq) (add 498 (c226 s h eq) (add 507 (c227 s h eq) (add 510 (c228 s h eq) (add 513 (c229 s h eq) (add 648 (c232 s h eq) (add 696 (c234 s h eq) (add 463 (c371 s h eq) (add 511 (c464 s h eq) (add 514 (c472 s h eq) (add 553 (c480 s h eq) (add 843 (c521 s h eq) (add 845 (c348 s h eq) (add 844 (c447 s h eq) (add 856 (c451 s h eq) (add 679 (c496 s h eq) (add 803 (c5 s h) (add 790 (c440 s h eq) (add 802 (c441 s h eq) (add 814 (c443 s h eq) (add 826 (c444 s h eq) (add 847 (c448 s h eq) (add 850 (c449 s h eq) (add 862 (c452 s h eq) (add 892 (c453 s h eq) (add 895 (c454 s h eq) (add 898 (c455 s h eq) (add 937 (c456 s h eq) (add 1033 (c458 s h eq) (add 459 (c422 s h eq) (add 427 (c527 s h eq) (add 418 (c528 s h eq) (add 499 (c1 s h) (add 417 (c407 s h eq) (add 489 (c410 s h eq) (add 552 (c411 s h eq) (add 594 (c412 s h eq) (add 678 (c413 s h eq) (add 426 (c409 s h eq) (add 468 (c0 s h) (add 808 (c442 s h eq) (add 853 (c450 s h eq) (add 1012 (c457 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c530 : Cut (present s) (2^464 ||| 2^468 ||| 2^1790) (2^427) := propagate (add 1035 (c100 s h eq) (add 915 (c75 s h eq) (add 807 (c60 s h eq) (add 1323 (c113 s h eq) (add 939 (c82 s h eq) (add 825 (c63 s h eq) (add 846 (c66 s h eq) (add 1233 (c111 s h eq) (add 852 (c68 s h eq) (add 987 (c91 s h eq) (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 559 (c34 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 1037 (c102 s h eq) (add 917 (c77 s h eq) (add 809 (c61 s h eq) (add 941 (c84 s h eq) (add 827 (c64 s h eq) (add 848 (c67 s h eq) (add 2387 (c172 s h eq) (add 854 (c69 s h eq) (add 2393 (c173 s h eq) (add 989 (c93 s h eq) (add 901 (c73 s h eq) (add 904 (c74 s h eq) (add 1036 (c101 s h eq) (add 1039 (c103 s h eq) (add 1042 (c104 s h eq) (add 916 (c76 s h eq) (add 1045 (c105 s h eq) (add 919 (c78 s h eq) (add 922 (c79 s h eq) (add 925 (c80 s h eq) (add 928 (c81 s h eq) (add 1060 (c106 s h eq) (add 811 (c62 s h eq) (add 940 (c83 s h eq) (add 1327 (c114 s h eq) (add 943 (c85 s h eq) (add 946 (c86 s h eq) (add 949 (c87 s h eq) (add 1282 (c112 s h eq) (add 952 (c88 s h eq) (add 1081 (c107 s h eq) (add 1084 (c108 s h eq) (add 835 (c65 s h eq) (add 970 (c89 s h eq) (add 976 (c90 s h eq) (add 1105 (c109 s h eq) (add 1108 (c110 s h eq) (add 859 (c70 s h eq) (add 988 (c92 s h eq) (add 991 (c94 s h eq) (add 994 (c95 s h eq) (add 997 (c96 s h eq) (add 1000 (c97 s h eq) (add 874 (c71 s h eq) (add 880 (c72 s h eq) (add 1015 (c98 s h eq) (add 1018 (c99 s h eq) (add 1575 (c115 s h eq) (add 1578 (c117 s h eq) (add 1965 (c166 s h eq) (add 1593 (c119 s h eq) (add 1602 (c121 s h eq) (add 1737 (c144 s h eq) (add 1749 (c147 s h eq) (add 2037 (c167 s h eq) (add 1647 (c126 s h eq) (add 1653 (c129 s h eq) (add 1576 (c116 s h eq) (add 1579 (c118 s h eq) (add 2350 (c170 s h eq) (add 1594 (c120 s h eq) (add 1603 (c122 s h eq) (add 2374 (c171 s h eq) (add 1738 (c145 s h eq) (add 1750 (c148 s h eq) (add 1654 (c130 s h eq) (add 1648 (c127 s h eq) (add 697 (c503 s h eq) (add 553 (c480 s h eq) (add 514 (c472 s h eq) (add 511 (c464 s h eq) (add 463 (c371 s h eq) (add 1650 (c277 s h eq) (add 1641 (c276 s h eq) (add 1744 (c217 s h eq) (add 1651 (c216 s h eq) (add 1642 (c215 s h eq) (add 1013 (c214 s h eq) (add 938 (c213 s h eq) (add 857 (c212 s h eq) (add 851 (c211 s h eq) (add 936 (c208 s h eq) (add 855 (c207 s h eq) (add 849 (c206 s h eq) (add 831 (c205 s h eq) (add 1747 (c529 s h eq) (add 1034 (c353 s h eq) (add 893 (c351 s h eq) (add 838 (c347 s h eq) (add 832 (c346 s h eq) (add 833 (c345 s h eq) (add 1032 (c343 s h eq) (add 1011 (c342 s h eq) (add 891 (c341 s h eq) (add 801 (c427 s h eq) (add 1581 (c435 s h eq) (add 1743 (c437 s h eq) (add 808 (c442 s h eq) (add 853 (c450 s h eq) (add 1012 (c457 s h eq) (add 679 (c497 s h eq) (add 418 (c223 s h eq) (add 843 (c3 s h) (add 499 (c1 s h) (add 845 (c348 s h eq) (add 1746 (c438 s h eq) (add 844 (c447 s h eq) (add 856 (c451 s h eq) (add 1582 (c408 s h eq) (add 803 (c5 s h) (add 1570 (c344 s h eq) (add 1605 (c436 s h eq) (add 790 (c440 s h eq) (add 802 (c441 s h eq) (add 814 (c443 s h eq) (add 826 (c444 s h eq) (add 847 (c448 s h eq) (add 850 (c449 s h eq) (add 862 (c452 s h eq) (add 892 (c453 s h eq) (add 895 (c454 s h eq) (add 898 (c455 s h eq) (add 937 (c456 s h eq) (add 1033 (c458 s h eq) (add 1569 (c434 s h eq) (add 1021 (c4 s h) (add 1600 (c460 s h eq) (add 1599 (c459 s h eq) (add 1557 (c6 s h) (add 1558 (c311 s h eq) (add 1606 (c313 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c531 : Cut (present s) (2^464 ||| 2^499) (2^468 ||| 2^459) := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 696 (c234 s h eq) (add 648 (c232 s h eq) (add 513 (c229 s h eq) (add 510 (c228 s h eq) (add 507 (c227 s h eq) (add 498 (c226 s h eq) (add 474 (c224 s h eq) (add 465 (c222 s h eq) (add 462 (c221 s h eq) (add 450 (c220 s h eq) (add 429 (c219 s h eq) (add 405 (c406 s h eq) (add 417 (c407 s h eq) (add 489 (c410 s h eq) (add 552 (c411 s h eq) (add 594 (c412 s h eq) (add 678 (c413 s h eq) (add 426 (c409 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c532 : Cut (present s) (2^464 ||| 2^843 ||| 2^1790) (2^427) := propagate (add 1037 (c102 s h eq) (add 917 (c77 s h eq) (add 809 (c61 s h eq) (add 941 (c84 s h eq) (add 827 (c64 s h eq) (add 848 (c67 s h eq) (add 2387 (c172 s h eq) (add 854 (c69 s h eq) (add 2393 (c173 s h eq) (add 989 (c93 s h eq) (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 468 (c530 s h eq) (add 697 (c503 s h eq) (add 553 (c480 s h eq) (add 514 (c472 s h eq) (add 511 (c464 s h eq) (add 463 (c371 s h eq) (add 696 (c234 s h eq) (add 648 (c232 s h eq) (add 513 (c229 s h eq) (add 510 (c228 s h eq) (add 507 (c227 s h eq) (add 498 (c226 s h eq) (add 474 (c224 s h eq) (add 465 (c222 s h eq) (add 462 (c221 s h eq) (add 450 (c220 s h eq) (add 429 (c219 s h eq) (add 1013 (c214 s h eq) (add 938 (c213 s h eq) (add 857 (c212 s h eq) (add 851 (c211 s h eq) (add 1034 (c353 s h eq) (add 893 (c351 s h eq) (add 833 (c345 s h eq) (add 845 (c348 s h eq) (add 679 (c496 s h eq) (add 803 (c5 s h) (add 459 (c422 s h eq) (add 499 (c531 s h eq) (add 418 (c1 s h) (add 405 (c180 s h eq) (add 417 (c181 s h eq) (add 489 (c225 s h eq) (add 552 (c230 s h eq) (add 678 (c233 s h eq) (add 426 (c218 s h eq) (add 594 (c231 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c533 : Cut (present s) (2^405 ||| 2^464) (2^499 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 697 (c503 s h eq) (add 553 (c480 s h eq) (add 514 (c472 s h eq) (add 511 (c464 s h eq) (add 463 (c371 s h eq) (add 418 (c180 s h eq) (add 679 (c493 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c534 : Cut (present s) (2^417 ||| 2^464) (2^499 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 697 (c503 s h eq) (add 553 (c480 s h eq) (add 514 (c472 s h eq) (add 511 (c464 s h eq) (add 463 (c371 s h eq) (add 418 (c181 s h eq) (add 679 (c494 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c535 : Cut (present s) (2^426 ||| 2^464) (2^499 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 697 (c503 s h eq) (add 553 (c480 s h eq) (add 514 (c472 s h eq) (add 511 (c464 s h eq) (add 463 (c371 s h eq) (add 679 (c495 s h eq) (add 418 (c218 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c536 : Cut (present s) (2^464 ||| 2^489) (2^499 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 697 (c503 s h eq) (add 553 (c480 s h eq) (add 514 (c472 s h eq) (add 511 (c464 s h eq) (add 463 (c371 s h eq) (add 418 (c225 s h eq) (add 679 (c498 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c537 : Cut (present s) (2^464 ||| 2^552) (2^499 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 697 (c503 s h eq) (add 553 (c480 s h eq) (add 514 (c472 s h eq) (add 511 (c464 s h eq) (add 463 (c371 s h eq) (add 418 (c230 s h eq) (add 679 (c499 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c538 : Cut (present s) (2^464 ||| 2^594) (2^499 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 697 (c503 s h eq) (add 553 (c480 s h eq) (add 514 (c472 s h eq) (add 511 (c464 s h eq) (add 463 (c371 s h eq) (add 418 (c231 s h eq) (add 679 (c500 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c539 : Cut (present s) (2^464 ||| 2^1790) (2^427) := propagate (add 1035 (c100 s h eq) (add 915 (c75 s h eq) (add 807 (c60 s h eq) (add 939 (c82 s h eq) (add 825 (c63 s h eq) (add 846 (c66 s h eq) (add 852 (c68 s h eq) (add 987 (c91 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 697 (c503 s h eq) (add 553 (c480 s h eq) (add 514 (c472 s h eq) (add 511 (c464 s h eq) (add 463 (c371 s h eq) (add 696 (c234 s h eq) (add 648 (c232 s h eq) (add 513 (c229 s h eq) (add 510 (c228 s h eq) (add 507 (c227 s h eq) (add 498 (c226 s h eq) (add 474 (c224 s h eq) (add 465 (c222 s h eq) (add 462 (c221 s h eq) (add 450 (c220 s h eq) (add 429 (c219 s h eq) (add 936 (c208 s h eq) (add 855 (c207 s h eq) (add 849 (c206 s h eq) (add 831 (c205 s h eq) (add 1032 (c343 s h eq) (add 1011 (c342 s h eq) (add 891 (c341 s h eq) (add 468 (c530 s h eq) (add 843 (c532 s h eq) (add 801 (c3 s h) (add 459 (c414 s h eq) (add 499 (c531 s h eq) (add 405 (c533 s h eq) (add 417 (c534 s h eq) (add 426 (c535 s h eq) (add 489 (c536 s h eq) (add 552 (c537 s h eq) (add 594 (c538 s h eq) (add 678 (c0 s h) (add 679 (c501 s h eq) (add 418 (c233 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c540 : Cut (present s) (2^464 ||| 2^1790) 0 := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 429 (c219 s h eq) (add 450 (c220 s h eq) (add 462 (c221 s h eq) (add 465 (c222 s h eq) (add 474 (c224 s h eq) (add 498 (c226 s h eq) (add 507 (c227 s h eq) (add 510 (c228 s h eq) (add 513 (c229 s h eq) (add 648 (c232 s h eq) (add 696 (c234 s h eq) (add 427 (c539 s h eq) (add 426 (c250 s h eq) (add 468 (c264 s h eq) (add 594 (c272 s h eq) (add 678 (c274 s h eq) (add 405 (c278 s h eq) (add 489 (c281 s h eq) (add 552 (c282 s h eq) (add 417 (c279 s h eq) (add 459 (c280 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c541 : Cut (present s) (2^417 ||| 2^427 ||| 2^1790) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 560 (c35 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 515 (c238 s h eq) (add 512 (c237 s h eq) (add 500 (c236 s h eq) (add 428 (c235 s h eq) (add 464 (c540 s h eq) (add 680 (c513 s h eq) (add 419 (c258 s h eq) (add 554 (c284 s h eq) (add 698 (c354 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c542 : Cut (present s) (2^427 ||| 2^450 ||| 2^1748) (2^1747) := propagate (add 1575 (c115 s h eq) (add 1578 (c117 s h eq) (add 1965 (c166 s h eq) (add 1593 (c119 s h eq) (add 1602 (c121 s h eq) (add 1737 (c144 s h eq) (add 1749 (c147 s h eq) (add 2037 (c167 s h eq) (add 1647 (c126 s h eq) (add 1653 (c129 s h eq) (add 1576 (c116 s h eq) (add 1579 (c118 s h eq) (add 2350 (c170 s h eq) (add 1594 (c120 s h eq) (add 1603 (c122 s h eq) (add 2374 (c171 s h eq) (add 1738 (c145 s h eq) (add 1750 (c148 s h eq) (add 1654 (c130 s h eq) (add 1648 (c127 s h eq) (add 1744 (c249 s h eq) (add 1651 (c248 s h eq) (add 1606 (c247 s h eq) (add 1600 (c246 s h eq) (add 1582 (c245 s h eq) (add 1743 (c244 s h eq) (add 1650 (c243 s h eq) (add 1605 (c242 s h eq) (add 1599 (c241 s h eq) (add 1581 (c240 s h eq) (add 1569 (c317 s h eq) (add 1641 (c318 s h eq) (add 1746 (c319 s h eq) (add 1642 (c320 s h eq) (add 1557 (c6 s h) (add 1558 (c311 s h eq) (add 1570 (c339 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c543 : Cut (present s) (2^427 ||| 2^462 ||| 2^1790) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 560 (c35 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 515 (c238 s h eq) (add 512 (c237 s h eq) (add 500 (c236 s h eq) (add 428 (c235 s h eq) (add 464 (c540 s h eq) (add 680 (c513 s h eq) (add 698 (c358 s h eq) (add 419 (c262 s h eq) (add 554 (c287 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c544 : Cut (present s) (2^427 ||| 2^465 ||| 2^1790) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 560 (c35 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 515 (c238 s h eq) (add 512 (c237 s h eq) (add 500 (c236 s h eq) (add 428 (c235 s h eq) (add 464 (c540 s h eq) (add 680 (c513 s h eq) (add 419 (c263 s h eq) (add 554 (c288 s h eq) (add 698 (c359 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c545 : Cut (present s) (2^427 ||| 2^498 ||| 2^1790) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 560 (c35 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 515 (c238 s h eq) (add 512 (c237 s h eq) (add 500 (c236 s h eq) (add 428 (c235 s h eq) (add 464 (c540 s h eq) (add 680 (c513 s h eq) (add 419 (c267 s h eq) (add 554 (c292 s h eq) (add 698 (c362 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c546 : Cut (present s) (2^427 ||| 2^507 ||| 2^1790) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 560 (c35 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 515 (c238 s h eq) (add 512 (c237 s h eq) (add 500 (c236 s h eq) (add 428 (c235 s h eq) (add 464 (c540 s h eq) (add 680 (c513 s h eq) (add 419 (c268 s h eq) (add 554 (c293 s h eq) (add 698 (c363 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c547 : Cut (present s) (2^427 ||| 2^510 ||| 2^1790) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 560 (c35 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 515 (c238 s h eq) (add 512 (c237 s h eq) (add 500 (c236 s h eq) (add 428 (c235 s h eq) (add 464 (c540 s h eq) (add 680 (c513 s h eq) (add 419 (c269 s h eq) (add 554 (c294 s h eq) (add 698 (c364 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c548 : Cut (present s) (2^427 ||| 2^513 ||| 2^1790) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 560 (c35 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 515 (c238 s h eq) (add 512 (c237 s h eq) (add 500 (c236 s h eq) (add 428 (c235 s h eq) (add 464 (c540 s h eq) (add 680 (c513 s h eq) (add 419 (c270 s h eq) (add 554 (c295 s h eq) (add 698 (c365 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c549 : Cut (present s) (2^427 ||| 2^648 ||| 2^1790) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 560 (c35 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 515 (c238 s h eq) (add 512 (c237 s h eq) (add 500 (c236 s h eq) (add 428 (c235 s h eq) (add 464 (c540 s h eq) (add 680 (c513 s h eq) (add 419 (c273 s h eq) (add 554 (c298 s h eq) (add 698 (c368 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c550 : Cut (present s) (2^427 ||| 2^696 ||| 2^1790) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 560 (c35 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 515 (c238 s h eq) (add 512 (c237 s h eq) (add 500 (c236 s h eq) (add 428 (c235 s h eq) (add 464 (c540 s h eq) (add 680 (c513 s h eq) (add 419 (c275 s h eq) (add 554 (c300 s h eq) (add 698 (c370 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c551 : Cut (present s) (2^428 ||| 2^459) (2^1747 ||| 2^1570 ||| 2^679 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 1576 (c116 s h eq) (add 1579 (c118 s h eq) (add 2350 (c170 s h eq) (add 1594 (c120 s h eq) (add 1603 (c122 s h eq) (add 2374 (c171 s h eq) (add 1738 (c145 s h eq) (add 1750 (c148 s h eq) (add 1654 (c130 s h eq) (add 1648 (c127 s h eq) (add 418 (c190 s h eq) (add 1582 (c182 s h eq) (add 1600 (c183 s h eq) (add 1606 (c184 s h eq) (add 1651 (c185 s h eq) (add 1744 (c186 s h eq) (add 499 (c400 s h eq) (add 511 (c463 s h eq) (add 514 (c471 s h eq) (add 553 (c479 s h eq) (add 463 (c388 s h eq) (add 697 (c1 s h) (add 1558 (c509 s h eq) (add 1642 (c511 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c552 : Cut (present s) (2^500) 0 := propagate (add 697 (c504 s h eq) (add 0 (c522 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c553 : Cut (present s) (2^512) 0 := propagate (add 697 (c505 s h eq) (add 0 (c523 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c554 : Cut (present s) (2^515) 0 := propagate (add 697 (c506 s h eq) (add 0 (c524 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c555 : Cut (present s) (2^459 ||| 2^1790) (2^427) := propagate (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 515 (c554 s h eq) (add 512 (c553 s h eq) (add 500 (c552 s h eq) (add 560 (c35 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 464 (c540 s h eq) (add 1747 (c529 s h eq) (add 680 (c513 s h eq) (add 418 (c190 s h eq) (add 419 (c261 s h eq) (add 554 (c286 s h eq) (add 698 (c357 s h eq) (add 428 (c2 s h) (add 499 (c400 s h eq) (add 511 (c463 s h eq) (add 514 (c471 s h eq) (add 553 (c479 s h eq) (add 679 (c487 s h eq) (add 463 (c388 s h eq) (add 1570 (c551 s h eq) (add 697 (c1 s h) (add 0 (c510 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c556 : Cut (present s) (2^428 ||| 2^463) (2^468 ||| 2^459) := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 678 (c203 s h eq) (add 594 (c201 s h eq) (add 552 (c200 s h eq) (add 513 (c199 s h eq) (add 510 (c198 s h eq) (add 498 (c196 s h eq) (add 489 (c195 s h eq) (add 474 (c194 s h eq) (add 465 (c192 s h eq) (add 429 (c188 s h eq) (add 426 (c187 s h eq) (add 450 (c378 s h eq) (add 462 (c379 s h eq) (add 648 (c383 s h eq) (add 696 (c385 s h eq) (add 405 (c386 s h eq) (add 417 (c387 s h eq) (add 507 (c389 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c557 : Cut (present s) (2^418 ||| 2^428) (2^468 ||| 2^459) := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 678 (c203 s h eq) (add 594 (c201 s h eq) (add 552 (c200 s h eq) (add 513 (c199 s h eq) (add 510 (c198 s h eq) (add 498 (c196 s h eq) (add 489 (c195 s h eq) (add 474 (c194 s h eq) (add 465 (c192 s h eq) (add 429 (c188 s h eq) (add 426 (c187 s h eq) (add 405 (c180 s h eq) (add 417 (c181 s h eq) (add 450 (c189 s h eq) (add 507 (c197 s h eq) (add 648 (c202 s h eq) (add 696 (c204 s h eq) (add 462 (c191 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c558 : Cut (present s) (2^428) (2^1747 ||| 2^468 ||| 2^459 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 1576 (c116 s h eq) (add 1579 (c118 s h eq) (add 2350 (c170 s h eq) (add 1594 (c120 s h eq) (add 1603 (c122 s h eq) (add 2374 (c171 s h eq) (add 1738 (c145 s h eq) (add 1750 (c148 s h eq) (add 1654 (c130 s h eq) (add 1648 (c127 s h eq) (add 1582 (c182 s h eq) (add 1600 (c183 s h eq) (add 1606 (c184 s h eq) (add 1651 (c185 s h eq) (add 1744 (c186 s h eq) (add 499 (c400 s h eq) (add 511 (c463 s h eq) (add 514 (c471 s h eq) (add 553 (c479 s h eq) (add 679 (c487 s h eq) (add 463 (c556 s h eq) (add 418 (c557 s h eq) (add 697 (c1 s h) (add 1558 (c509 s h eq) (add 1570 (c510 s h eq) (add 1642 (c511 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c559 : Cut (present s) (2^419) (2^468 ||| 2^459 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 418 (c174 s h eq) (add 405 (c257 s h eq) (add 417 (c258 s h eq) (add 429 (c259 s h eq) (add 465 (c263 s h eq) (add 489 (c266 s h eq) (add 498 (c267 s h eq) (add 507 (c268 s h eq) (add 510 (c269 s h eq) (add 513 (c270 s h eq) (add 552 (c271 s h eq) (add 499 (c399 s h eq) (add 511 (c462 s h eq) (add 514 (c470 s h eq) (add 553 (c478 s h eq) (add 679 (c486 s h eq) (add 697 (c502 s h eq) (add 463 (c1 s h) (add 426 (c377 s h eq) (add 450 (c378 s h eq) (add 462 (c379 s h eq) (add 474 (c381 s h eq) (add 594 (c382 s h eq) (add 648 (c383 s h eq) (add 678 (c384 s h eq) (add 696 (c385 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c560 : Cut (present s) (2^554) (2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 418 (c178 s h eq) (add 463 (c375 s h eq) (add 499 (c404 s h eq) (add 511 (c468 s h eq) (add 514 (c476 s h eq) (add 553 (c484 s h eq) (add 679 (c491 s h eq) (add 697 (c507 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c561 : Cut (present s) (2^698) (2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 418 (c179 s h eq) (add 463 (c376 s h eq) (add 499 (c405 s h eq) (add 511 (c469 s h eq) (add 514 (c477 s h eq) (add 553 (c485 s h eq) (add 679 (c492 s h eq) (add 697 (c508 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c562 : Cut (present s) (2^419) (2^459 ||| 2^427) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 418 (c174 s h eq) (add 499 (c399 s h eq) (add 511 (c462 s h eq) (add 514 (c470 s h eq) (add 553 (c478 s h eq) (add 679 (c486 s h eq) (add 697 (c502 s h eq) (add 468 (c559 s h eq) (add 463 (c1 s h) (add 0 (c380 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c563 : Cut (present s) (2^1790) (2^427) := propagate (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 515 (c554 s h eq) (add 512 (c553 s h eq) (add 500 (c552 s h eq) (add 560 (c35 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 464 (c540 s h eq) (add 1747 (c529 s h eq) (add 680 (c513 s h eq) (add 459 (c555 s h eq) (add 554 (c560 s h eq) (add 698 (c561 s h eq) (add 419 (c562 s h eq) (add 428 (c2 s h) (add 468 (c193 s h eq) (add 0 (c558 s h eq) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c564 : Cut (present s) (2^419 ||| 2^1790) 0 := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 427 (c563 s h eq) (add 696 (c550 s h eq) (add 648 (c549 s h eq) (add 513 (c548 s h eq) (add 510 (c547 s h eq) (add 507 (c546 s h eq) (add 498 (c545 s h eq) (add 465 (c544 s h eq) (add 462 (c543 s h eq) (add 417 (c541 s h eq) (add 552 (c282 s h eq) (add 489 (c281 s h eq) (add 678 (c274 s h eq) (add 594 (c272 s h eq) (add 474 (c265 s h eq) (add 468 (c264 s h eq) (add 429 (c251 s h eq) (add 426 (c250 s h eq) (add 405 (c257 s h eq) (add 459 (c261 s h eq) (add 450 (c260 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c565 : Cut (present s) (2^405 ||| 2^1790) 0 := propagate (add 1575 (c115 s h eq) (add 1578 (c117 s h eq) (add 1965 (c166 s h eq) (add 1593 (c119 s h eq) (add 1602 (c121 s h eq) (add 1737 (c144 s h eq) (add 1749 (c147 s h eq) (add 2037 (c167 s h eq) (add 1647 (c126 s h eq) (add 1653 (c129 s h eq) (add 1576 (c116 s h eq) (add 1579 (c118 s h eq) (add 2350 (c170 s h eq) (add 1594 (c120 s h eq) (add 1603 (c122 s h eq) (add 2374 (c171 s h eq) (add 1738 (c145 s h eq) (add 1750 (c148 s h eq) (add 1654 (c130 s h eq) (add 1648 (c127 s h eq) (add 427 (c563 s h eq) (add 1744 (c249 s h eq) (add 1651 (c248 s h eq) (add 1606 (c247 s h eq) (add 1600 (c246 s h eq) (add 1582 (c245 s h eq) (add 1743 (c244 s h eq) (add 1650 (c243 s h eq) (add 1605 (c242 s h eq) (add 1599 (c241 s h eq) (add 1581 (c240 s h eq) (add 1747 (c529 s h eq) (add 1569 (c302 s h eq) (add 1641 (c306 s h eq) (add 1746 (c309 s h eq) (add 1642 (c314 s h eq) (add 1557 (c6 s h) (add 1558 (c311 s h eq) (add 1570 (c312 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c566 : Cut (present s) (2^450 ||| 2^1790) 0 := propagate (add 1575 (c115 s h eq) (add 1578 (c117 s h eq) (add 1965 (c166 s h eq) (add 1593 (c119 s h eq) (add 1602 (c121 s h eq) (add 1737 (c144 s h eq) (add 1749 (c147 s h eq) (add 2037 (c167 s h eq) (add 1647 (c126 s h eq) (add 1653 (c129 s h eq) (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 515 (c554 s h eq) (add 512 (c553 s h eq) (add 500 (c552 s h eq) (add 560 (c35 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 1576 (c116 s h eq) (add 1579 (c118 s h eq) (add 2350 (c170 s h eq) (add 1594 (c120 s h eq) (add 1603 (c122 s h eq) (add 2374 (c171 s h eq) (add 1738 (c145 s h eq) (add 1750 (c148 s h eq) (add 1654 (c130 s h eq) (add 1648 (c127 s h eq) (add 1035 (c100 s h eq) (add 915 (c75 s h eq) (add 807 (c60 s h eq) (add 1323 (c113 s h eq) (add 939 (c82 s h eq) (add 825 (c63 s h eq) (add 846 (c66 s h eq) (add 1233 (c111 s h eq) (add 852 (c68 s h eq) (add 987 (c91 s h eq) (add 1037 (c102 s h eq) (add 917 (c77 s h eq) (add 809 (c61 s h eq) (add 941 (c84 s h eq) (add 827 (c64 s h eq) (add 848 (c67 s h eq) (add 2387 (c172 s h eq) (add 854 (c69 s h eq) (add 2393 (c173 s h eq) (add 989 (c93 s h eq) (add 419 (c564 s h eq) (add 427 (c563 s h eq) (add 938 (c256 s h eq) (add 936 (c255 s h eq) (add 1744 (c249 s h eq) (add 1651 (c248 s h eq) (add 1606 (c247 s h eq) (add 1600 (c246 s h eq) (add 1582 (c245 s h eq) (add 1743 (c244 s h eq) (add 1650 (c243 s h eq) (add 1605 (c242 s h eq) (add 1599 (c241 s h eq) (add 1581 (c240 s h eq) (add 428 (c235 s h eq) (add 464 (c540 s h eq) (add 1747 (c529 s h eq) (add 680 (c513 s h eq) (add 1034 (c353 s h eq) (add 893 (c351 s h eq) (add 833 (c345 s h eq) (add 1032 (c343 s h eq) (add 1011 (c342 s h eq) (add 891 (c341 s h eq) (add 849 (c316 s h eq) (add 1569 (c317 s h eq) (add 1641 (c318 s h eq) (add 1746 (c319 s h eq) (add 1642 (c320 s h eq) (add 831 (c340 s h eq) (add 698 (c356 s h eq) (add 1557 (c6 s h) (add 554 (c2 s h) (add 1558 (c311 s h eq) (add 851 (c283 s h eq) (add 1570 (c7 s h) (add 801 (c322 s h eq) (add 855 (c323 s h eq) (add 803 (c324 s h eq) (add 843 (c3 s h) (add 845 (c348 s h eq) (add 857 (c350 s h eq) (add 1013 (c352 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c567 : Cut (present s) (2^1790) 0 := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 515 (c554 s h eq) (add 512 (c553 s h eq) (add 500 (c552 s h eq) (add 560 (c35 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 680 (c513 s h eq) (add 464 (c540 s h eq) (add 427 (c563 s h eq) (add 428 (c235 s h eq) (add 426 (c250 s h eq) (add 429 (c251 s h eq) (add 468 (c264 s h eq) (add 474 (c265 s h eq) (add 594 (c272 s h eq) (add 678 (c274 s h eq) (add 489 (c281 s h eq) (add 552 (c282 s h eq) (add 417 (c541 s h eq) (add 462 (c543 s h eq) (add 465 (c544 s h eq) (add 498 (c545 s h eq) (add 507 (c546 s h eq) (add 510 (c547 s h eq) (add 513 (c548 s h eq) (add 648 (c549 s h eq) (add 696 (c550 s h eq) (add 419 (c564 s h eq) (add 405 (c565 s h eq) (add 450 (c566 s h eq) (add 459 (c0 s h) (add 554 (c286 s h eq) (add 698 (c357 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c568 : Cut (present s) (2^427 ||| 2^459) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 515 (c554 s h eq) (add 512 (c553 s h eq) (add 500 (c552 s h eq) (add 560 (c35 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 680 (c239 s h eq) (add 428 (c235 s h eq) (add 419 (c261 s h eq) (add 464 (c280 s h eq) (add 554 (c286 s h eq) (add 698 (c357 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c569 : Cut (present s) (2^419 ||| 2^427) 0 := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 459 (c568 s h eq) (add 552 (c282 s h eq) (add 489 (c281 s h eq) (add 678 (c274 s h eq) (add 594 (c272 s h eq) (add 474 (c265 s h eq) (add 468 (c264 s h eq) (add 429 (c251 s h eq) (add 426 (c250 s h eq) (add 405 (c257 s h eq) (add 417 (c258 s h eq) (add 465 (c263 s h eq) (add 498 (c267 s h eq) (add 507 (c268 s h eq) (add 510 (c269 s h eq) (add 513 (c270 s h eq) (add 450 (c260 s h eq) (add 462 (c262 s h eq) (add 648 (c273 s h eq) (add 696 (c275 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c570 : Cut (present s) (2^405 ||| 2^427) (2^1747) := propagate (add 1575 (c115 s h eq) (add 1578 (c117 s h eq) (add 1965 (c166 s h eq) (add 1593 (c119 s h eq) (add 1602 (c121 s h eq) (add 1737 (c144 s h eq) (add 1749 (c147 s h eq) (add 2037 (c167 s h eq) (add 1647 (c126 s h eq) (add 1653 (c129 s h eq) (add 1576 (c116 s h eq) (add 1579 (c118 s h eq) (add 2350 (c170 s h eq) (add 1594 (c120 s h eq) (add 1603 (c122 s h eq) (add 2374 (c171 s h eq) (add 1738 (c145 s h eq) (add 1750 (c148 s h eq) (add 1654 (c130 s h eq) (add 1648 (c127 s h eq) (add 1744 (c249 s h eq) (add 1651 (c248 s h eq) (add 1606 (c247 s h eq) (add 1600 (c246 s h eq) (add 1582 (c245 s h eq) (add 1743 (c244 s h eq) (add 1650 (c243 s h eq) (add 1605 (c242 s h eq) (add 1599 (c241 s h eq) (add 1581 (c240 s h eq) (add 1569 (c302 s h eq) (add 1641 (c306 s h eq) (add 1746 (c309 s h eq) (add 1642 (c314 s h eq) (add 1557 (c6 s h) (add 1558 (c311 s h eq) (add 1570 (c312 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c571 : Cut (present s) (2^427 ||| 2^554) 0 := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 1575 (c115 s h eq) (add 1578 (c117 s h eq) (add 1965 (c166 s h eq) (add 1593 (c119 s h eq) (add 1602 (c121 s h eq) (add 1737 (c144 s h eq) (add 1749 (c147 s h eq) (add 2037 (c167 s h eq) (add 1647 (c126 s h eq) (add 1653 (c129 s h eq) (add 1576 (c116 s h eq) (add 1579 (c118 s h eq) (add 2350 (c170 s h eq) (add 1594 (c120 s h eq) (add 1603 (c122 s h eq) (add 2374 (c171 s h eq) (add 1738 (c145 s h eq) (add 1750 (c148 s h eq) (add 1654 (c130 s h eq) (add 1648 (c127 s h eq) (add 1796 (c160 s h eq) (add 1670 (c133 s h eq) (add 1673 (c134 s h eq) (add 2060 (c169 s h eq) (add 1676 (c135 s h eq) (add 1679 (c136 s h eq) (add 1685 (c137 s h eq) (add 1688 (c138 s h eq) (add 1691 (c139 s h eq) (add 1694 (c140 s h eq) (add 1697 (c141 s h eq) (add 1700 (c142 s h eq) (add 1829 (c161 s h eq) (add 1703 (c143 s h eq) (add 1832 (c162 s h eq) (add 1835 (c163 s h eq) (add 1838 (c164 s h eq) (add 1841 (c165 s h eq) (add 1790 (c567 s h eq) (add 1739 (c146 s h eq) (add 2387 (c172 s h eq) (add 1616 (c123 s h eq) (add 2051 (c168 s h eq) (add 1622 (c124 s h eq) (add 1751 (c149 s h eq) (add 2393 (c173 s h eq) (add 1628 (c125 s h eq) (add 1757 (c150 s h eq) (add 1760 (c151 s h eq) (add 1763 (c152 s h eq) (add 1766 (c153 s h eq) (add 1769 (c154 s h eq) (add 1772 (c155 s h eq) (add 1775 (c156 s h eq) (add 1649 (c128 s h eq) (add 1787 (c159 s h eq) (add 1781 (c157 s h eq) (add 1655 (c131 s h eq) (add 1784 (c158 s h eq) (add 1661 (c132 s h eq) (add 459 (c568 s h eq) (add 552 (c282 s h eq) (add 489 (c281 s h eq) (add 678 (c274 s h eq) (add 594 (c272 s h eq) (add 474 (c265 s h eq) (add 468 (c264 s h eq) (add 1583 (c254 s h eq) (add 1580 (c253 s h eq) (add 1577 (c252 s h eq) (add 429 (c251 s h eq) (add 426 (c250 s h eq) (add 1744 (c249 s h eq) (add 1651 (c248 s h eq) (add 1606 (c247 s h eq) (add 1600 (c246 s h eq) (add 1582 (c245 s h eq) (add 1743 (c244 s h eq) (add 1650 (c243 s h eq) (add 1605 (c242 s h eq) (add 1599 (c241 s h eq) (add 1581 (c240 s h eq) (add 417 (c284 s h eq) (add 465 (c288 s h eq) (add 498 (c292 s h eq) (add 507 (c293 s h eq) (add 510 (c294 s h eq) (add 513 (c295 s h eq) (add 648 (c298 s h eq) (add 696 (c300 s h eq) (add 1559 (c301 s h eq) (add 1601 (c327 s h eq) (add 1747 (c525 s h eq) (add 462 (c287 s h eq) (add 405 (c570 s h eq) (add 450 (c0 s h) (add 1569 (c317 s h eq) (add 1641 (c318 s h eq) (add 1746 (c319 s h eq) (add 1642 (c320 s h eq) (add 1595 (c326 s h eq) (add 1604 (c328 s h eq) (add 1745 (c338 s h eq) (add 1748 (c542 s h eq) (add 1557 (c6 s h) (add 1558 (c311 s h eq) (add 1607 (c329 s h eq) (add 1570 (c7 s h) (add 1571 (c325 s h eq) (add 1613 (c330 s h eq) (add 1619 (c331 s h eq) (add 1625 (c332 s h eq) (add 1631 (c333 s h eq) (add 1652 (c335 s h eq) (add 1664 (c336 s h eq) (add 1667 (c337 s h eq) (add 1643 (c334 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c572 : Cut (present s) (2^427 ||| 2^698) 0 := propagate (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 459 (c568 s h eq) (add 552 (c282 s h eq) (add 489 (c281 s h eq) (add 678 (c274 s h eq) (add 594 (c272 s h eq) (add 474 (c265 s h eq) (add 468 (c264 s h eq) (add 429 (c251 s h eq) (add 426 (c250 s h eq) (add 417 (c354 s h eq) (add 450 (c356 s h eq) (add 462 (c358 s h eq) (add 465 (c359 s h eq) (add 498 (c362 s h eq) (add 507 (c363 s h eq) (add 510 (c364 s h eq) (add 513 (c365 s h eq) (add 648 (c368 s h eq) (add 696 (c370 s h eq) (add 1747 (c526 s h eq) (add 405 (c0 s h) (add 0 (c570 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c573 : Cut (present s) (2^427) 0 := propagate (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 515 (c554 s h eq) (add 512 (c553 s h eq) (add 500 (c552 s h eq) (add 560 (c35 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 428 (c235 s h eq) (add 680 (c239 s h eq) (add 426 (c250 s h eq) (add 429 (c251 s h eq) (add 468 (c264 s h eq) (add 474 (c265 s h eq) (add 594 (c272 s h eq) (add 678 (c274 s h eq) (add 489 (c281 s h eq) (add 552 (c282 s h eq) (add 459 (c568 s h eq) (add 419 (c569 s h eq) (add 554 (c571 s h eq) (add 698 (c572 s h eq) (add 464 (c2 s h) (add 450 (c220 s h eq) (add 462 (c221 s h eq) (add 465 (c222 s h eq) (add 498 (c226 s h eq) (add 507 (c227 s h eq) (add 510 (c228 s h eq) (add 513 (c229 s h eq) (add 648 (c232 s h eq) (add 696 (c234 s h eq) (add 405 (c278 s h eq) (add 417 (c279 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c574 : Cut (present s) (2^554) 0 := propagate (add 427 (c573 s h eq) (add 0 (c560 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c575 : Cut (present s) (2^698) 0 := propagate (add 427 (c573 s h eq) (add 0 (c561 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c576 : Cut (present s) (2^405) (2^468 ||| 2^459) := propagate (add 1575 (c115 s h eq) (add 1578 (c117 s h eq) (add 1965 (c166 s h eq) (add 1593 (c119 s h eq) (add 1602 (c121 s h eq) (add 1737 (c144 s h eq) (add 1749 (c147 s h eq) (add 2037 (c167 s h eq) (add 1647 (c126 s h eq) (add 1653 (c129 s h eq) (add 427 (c573 s h eq) (add 698 (c575 s h eq) (add 554 (c574 s h eq) (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 515 (c554 s h eq) (add 512 (c553 s h eq) (add 500 (c552 s h eq) (add 560 (c35 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 1037 (c102 s h eq) (add 917 (c77 s h eq) (add 809 (c61 s h eq) (add 941 (c84 s h eq) (add 827 (c64 s h eq) (add 848 (c67 s h eq) (add 2387 (c172 s h eq) (add 854 (c69 s h eq) (add 2393 (c173 s h eq) (add 989 (c93 s h eq) (add 419 (c562 s h eq) (add 1569 (c302 s h eq) (add 1581 (c303 s h eq) (add 1599 (c304 s h eq) (add 1605 (c305 s h eq) (add 1641 (c306 s h eq) (add 1650 (c307 s h eq) (add 1743 (c308 s h eq) (add 1746 (c309 s h eq) (add 1747 (c315 s h eq) (add 499 (c406 s h eq) (add 1557 (c6 s h) (add 428 (c558 s h eq) (add 464 (c533 s h eq) (add 833 (c310 s h eq) (add 680 (c2 s h) (add 803 (c390 s h eq) (add 845 (c392 s h eq) (add 851 (c393 s h eq) (add 857 (c394 s h eq) (add 893 (c395 s h eq) (add 938 (c396 s h eq) (add 1013 (c397 s h eq) (add 1034 (c398 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c577 : Cut (present s) (2^680) 0 := propagate (add 1037 (c102 s h eq) (add 917 (c77 s h eq) (add 809 (c61 s h eq) (add 941 (c84 s h eq) (add 827 (c64 s h eq) (add 848 (c67 s h eq) (add 2387 (c172 s h eq) (add 854 (c69 s h eq) (add 2393 (c173 s h eq) (add 989 (c93 s h eq) (add 803 (c390 s h eq) (add 833 (c391 s h eq) (add 845 (c392 s h eq) (add 851 (c393 s h eq) (add 857 (c394 s h eq) (add 893 (c395 s h eq) (add 938 (c396 s h eq) (add 1013 (c397 s h eq) (add 1034 (c398 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c578 : Cut (present s) (2^428) (2^468 ||| 2^459) := propagate (add 427 (c573 s h eq) (add 1747 (c517 s h eq) (add 0 (c558 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c579 : Cut (present s) (2^464 ||| 2^678) (2^499) := propagate (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 427 (c573 s h eq) (add 1327 (c114 s h eq) (add 559 (c34 s h eq) (add 1282 (c112 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 697 (c503 s h eq) (add 553 (c480 s h eq) (add 514 (c472 s h eq) (add 511 (c464 s h eq) (add 463 (c371 s h eq) (add 679 (c501 s h eq) (add 418 (c233 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c580 : Cut (present s) 0 (2^468 ||| 2^459) := propagate (add 698 (c575 s h eq) (add 554 (c574 s h eq) (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 515 (c554 s h eq) (add 512 (c553 s h eq) (add 500 (c552 s h eq) (add 560 (c35 s h eq) (add 680 (c577 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 427 (c573 s h eq) (add 516 (c17 s h eq) (add 519 (c20 s h eq) (add 522 (c21 s h eq) (add 525 (c24 s h eq) (add 654 (c48 s h eq) (add 531 (c25 s h eq) (add 534 (c26 s h eq) (add 537 (c29 s h eq) (add 540 (c30 s h eq) (add 546 (c31 s h eq) (add 675 (c49 s h eq) (add 1965 (c166 s h eq) (add 1323 (c113 s h eq) (add 423 (c9 s h eq) (add 681 (c50 s h eq) (add 555 (c32 s h eq) (add 684 (c51 s h eq) (add 558 (c33 s h eq) (add 561 (c36 s h eq) (add 564 (c37 s h eq) (add 441 (c10 s h eq) (add 570 (c38 s h eq) (add 699 (c52 s h eq) (add 702 (c53 s h eq) (add 705 (c56 s h eq) (add 708 (c57 s h eq) (add 585 (c39 s h eq) (add 1233 (c111 s h eq) (add 720 (c58 s h eq) (add 726 (c59 s h eq) (add 603 (c40 s h eq) (add 606 (c41 s h eq) (add 609 (c44 s h eq) (add 612 (c45 s h eq) (add 618 (c46 s h eq) (add 495 (c13 s h eq) (add 2037 (c167 s h eq) (add 501 (c14 s h eq) (add 630 (c47 s h eq) (add 419 (c562 s h eq) (add 405 (c576 s h eq) (add 428 (c578 s h eq) (add 464 (c2 s h) (add 499 (c531 s h eq) (add 417 (c534 s h eq) (add 426 (c535 s h eq) (add 429 (c219 s h eq) (add 450 (c220 s h eq) (add 462 (c221 s h eq) (add 465 (c222 s h eq) (add 474 (c224 s h eq) (add 489 (c536 s h eq) (add 498 (c226 s h eq) (add 507 (c227 s h eq) (add 510 (c228 s h eq) (add 513 (c229 s h eq) (add 552 (c537 s h eq) (add 594 (c538 s h eq) (add 648 (c232 s h eq) (add 678 (c579 s h eq) (add 696 (c234 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c581 : Cut (present s) 0 (2^459) := propagate (add 698 (c575 s h eq) (add 554 (c574 s h eq) (add 518 (c19 s h eq) (add 2060 (c169 s h eq) (add 524 (c23 s h eq) (add 536 (c28 s h eq) (add 515 (c554 s h eq) (add 512 (c553 s h eq) (add 500 (c552 s h eq) (add 560 (c35 s h eq) (add 680 (c577 s h eq) (add 704 (c55 s h eq) (add 2051 (c168 s h eq) (add 608 (c43 s h eq) (add 509 (c16 s h eq) (add 491 (c12 s h eq) (add 1035 (c100 s h eq) (add 915 (c75 s h eq) (add 807 (c60 s h eq) (add 1323 (c113 s h eq) (add 939 (c82 s h eq) (add 825 (c63 s h eq) (add 846 (c66 s h eq) (add 1233 (c111 s h eq) (add 852 (c68 s h eq) (add 987 (c91 s h eq) (add 517 (c18 s h eq) (add 523 (c22 s h eq) (add 535 (c27 s h eq) (add 427 (c573 s h eq) (add 559 (c34 s h eq) (add 703 (c54 s h eq) (add 607 (c42 s h eq) (add 490 (c11 s h eq) (add 508 (c15 s h eq) (add 1037 (c102 s h eq) (add 917 (c77 s h eq) (add 809 (c61 s h eq) (add 941 (c84 s h eq) (add 827 (c64 s h eq) (add 848 (c67 s h eq) (add 2387 (c172 s h eq) (add 854 (c69 s h eq) (add 2393 (c173 s h eq) (add 989 (c93 s h eq) (add 901 (c73 s h eq) (add 904 (c74 s h eq) (add 1036 (c101 s h eq) (add 1039 (c103 s h eq) (add 1042 (c104 s h eq) (add 916 (c76 s h eq) (add 1045 (c105 s h eq) (add 919 (c78 s h eq) (add 922 (c79 s h eq) (add 925 (c80 s h eq) (add 928 (c81 s h eq) (add 1060 (c106 s h eq) (add 811 (c62 s h eq) (add 940 (c83 s h eq) (add 1327 (c114 s h eq) (add 943 (c85 s h eq) (add 946 (c86 s h eq) (add 949 (c87 s h eq) (add 1282 (c112 s h eq) (add 952 (c88 s h eq) (add 1081 (c107 s h eq) (add 1084 (c108 s h eq) (add 835 (c65 s h eq) (add 970 (c89 s h eq) (add 976 (c90 s h eq) (add 1105 (c109 s h eq) (add 1108 (c110 s h eq) (add 859 (c70 s h eq) (add 988 (c92 s h eq) (add 991 (c94 s h eq) (add 994 (c95 s h eq) (add 997 (c96 s h eq) (add 1000 (c97 s h eq) (add 874 (c71 s h eq) (add 880 (c72 s h eq) (add 1015 (c98 s h eq) (add 1018 (c99 s h eq) (add 1575 (c115 s h eq) (add 1578 (c117 s h eq) (add 1965 (c166 s h eq) (add 1593 (c119 s h eq) (add 1602 (c121 s h eq) (add 1737 (c144 s h eq) (add 1749 (c147 s h eq) (add 2037 (c167 s h eq) (add 1647 (c126 s h eq) (add 1653 (c129 s h eq) (add 1576 (c116 s h eq) (add 1579 (c118 s h eq) (add 2350 (c170 s h eq) (add 1594 (c120 s h eq) (add 1603 (c122 s h eq) (add 2374 (c171 s h eq) (add 1738 (c145 s h eq) (add 1750 (c148 s h eq) (add 1654 (c130 s h eq) (add 1648 (c127 s h eq) (add 419 (c562 s h eq) (add 468 (c580 s h eq) (add 428 (c193 s h eq) (add 801 (c427 s h eq) (add 849 (c428 s h eq) (add 855 (c429 s h eq) (add 891 (c430 s h eq) (add 1032 (c431 s h eq) (add 893 (c432 s h eq) (add 1034 (c433 s h eq) (add 1581 (c435 s h eq) (add 1743 (c437 s h eq) (add 808 (c442 s h eq) (add 853 (c450 s h eq) (add 1012 (c457 s h eq) (add 679 (c497 s h eq) (add 464 (c2 s h) (add 831 (c205 s h eq) (add 936 (c208 s h eq) (add 1011 (c209 s h eq) (add 833 (c210 s h eq) (add 851 (c211 s h eq) (add 857 (c212 s h eq) (add 938 (c213 s h eq) (add 1013 (c214 s h eq) (add 1642 (c215 s h eq) (add 1651 (c216 s h eq) (add 1744 (c217 s h eq) (add 1641 (c276 s h eq) (add 1650 (c277 s h eq) (add 463 (c371 s h eq) (add 511 (c464 s h eq) (add 514 (c472 s h eq) (add 553 (c480 s h eq) (add 697 (c503 s h eq) (add 418 (c223 s h eq) (add 843 (c3 s h) (add 499 (c1 s h) (add 845 (c348 s h eq) (add 1746 (c438 s h eq) (add 844 (c447 s h eq) (add 856 (c451 s h eq) (add 1582 (c408 s h eq) (add 832 (c445 s h eq) (add 803 (c5 s h) (add 1605 (c436 s h eq) (add 790 (c440 s h eq) (add 802 (c441 s h eq) (add 814 (c443 s h eq) (add 826 (c444 s h eq) (add 838 (c446 s h eq) (add 847 (c448 s h eq) (add 850 (c449 s h eq) (add 862 (c452 s h eq) (add 892 (c453 s h eq) (add 895 (c454 s h eq) (add 898 (c455 s h eq) (add 937 (c456 s h eq) (add 1033 (c458 s h eq) (add 1570 (c439 s h eq) (add 1569 (c434 s h eq) (add 1021 (c4 s h) (add 1600 (c460 s h eq) (add 1747 (c461 s h eq) (add 1599 (c459 s h eq) (add 1557 (c6 s h) (add 1558 (c311 s h eq) (add 1606 (c313 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c582 : Cut (present s) (2^418) 0 := propagate (add 459 (c581 s h eq) (add 0 (c190 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c583 : Cut (present s) (2^419) 0 := propagate (add 459 (c581 s h eq) (add 0 (c261 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c584 : Cut (present s) (2^801) 0 := propagate (add 459 (c581 s h eq) (add 0 (c414 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c585 : Cut (present s) (2^831) 0 := propagate (add 459 (c581 s h eq) (add 0 (c415 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c586 : Cut (present s) (2^849) 0 := propagate (add 459 (c581 s h eq) (add 0 (c416 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c587 : Cut (present s) (2^855) 0 := propagate (add 459 (c581 s h eq) (add 0 (c417 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c588 : Cut (present s) (2^891) 0 := propagate (add 459 (c581 s h eq) (add 0 (c418 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c589 : Cut (present s) (2^936) 0 := propagate (add 459 (c581 s h eq) (add 0 (c419 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c590 : Cut (present s) (2^1011) 0 := propagate (add 459 (c581 s h eq) (add 0 (c420 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c591 : Cut (present s) (2^1032) 0 := propagate (add 459 (c581 s h eq) (add 0 (c421 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c592 : Cut (present s) (2^833) 0 := propagate (add 459 (c581 s h eq) (add 0 (c423 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c593 : Cut (present s) (2^893) 0 := propagate (add 459 (c581 s h eq) (add 0 (c424 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c594 : Cut (present s) (2^938) 0 := propagate (add 459 (c581 s h eq) (add 0 (c425 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c595 : Cut (present s) (2^1034) 0 := propagate (add 459 (c581 s h eq) (add 0 (c426 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c596 : Cut (present s) 0 (2^843) := propagate (add 936 (c589 s h eq) (add 987 (c91 s h eq) (add 831 (c585 s h eq) (add 852 (c68 s h eq) (add 891 (c588 s h eq) (add 1233 (c111 s h eq) (add 846 (c66 s h eq) (add 849 (c586 s h eq) (add 855 (c587 s h eq) (add 825 (c63 s h eq) (add 939 (c82 s h eq) (add 1323 (c113 s h eq) (add 801 (c584 s h eq) (add 807 (c60 s h eq) (add 1011 (c590 s h eq) (add 915 (c75 s h eq) (add 1035 (c100 s h eq) (add 1032 (c591 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c597 : Cut (present s) (2^845) 0 := propagate (add 843 (c596 s h eq) (add 0 (c348 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c598 : Cut (present s) (2^851) 0 := propagate (add 843 (c596 s h eq) (add 0 (c349 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c599 : Cut (present s) (2^857) 0 := propagate (add 843 (c596 s h eq) (add 0 (c350 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c600 : Cut (present s) (2^1013) 0 := propagate (add 843 (c596 s h eq) (add 0 (c352 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c601 : Cut (present s) (2^679) 0 := propagate (add 843 (c596 s h eq) (add 0 (c496 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c602 : Cut (present s) 0 (2^803) := propagate (add 845 (c597 s h eq) (add 989 (c93 s h eq) (add 893 (c593 s h eq) (add 2393 (c173 s h eq) (add 854 (c69 s h eq) (add 1013 (c600 s h eq) (add 2387 (c172 s h eq) (add 848 (c67 s h eq) (add 857 (c599 s h eq) (add 833 (c592 s h eq) (add 827 (c64 s h eq) (add 941 (c84 s h eq) (add 851 (c598 s h eq) (add 809 (c61 s h eq) (add 938 (c594 s h eq) (add 917 (c77 s h eq) (add 1037 (c102 s h eq) (add 1034 (c595 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c603 : Cut (present s) (2^464) 0 := propagate (add 803 (c602 s h eq) (add 459 (c581 s h eq) (add 843 (c596 s h eq) (add 0 (c422 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c604 : Cut (present s) 0 (2^428) := propagate (add 464 (c603 s h eq) (add 491 (c12 s h eq) (add 509 (c16 s h eq) (add 608 (c43 s h eq) (add 2051 (c168 s h eq) (add 704 (c55 s h eq) (add 680 (c577 s h eq) (add 560 (c35 s h eq) (add 419 (c583 s h eq) (add 500 (c552 s h eq) (add 512 (c553 s h eq) (add 515 (c554 s h eq) (add 536 (c28 s h eq) (add 524 (c23 s h eq) (add 2060 (c169 s h eq) (add 518 (c19 s h eq) (add 554 (c574 s h eq) (add 698 (c575 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c605 : Cut (present s) (2^499) 0 := propagate (add 428 (c604 s h eq) (add 0 (c400 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c606 : Cut (present s) (2^511) 0 := propagate (add 428 (c604 s h eq) (add 0 (c463 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c607 : Cut (present s) (2^514) 0 := propagate (add 428 (c604 s h eq) (add 0 (c471 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c608 : Cut (present s) (2^553) 0 := propagate (add 428 (c604 s h eq) (add 0 (c479 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c609 : Cut (present s) (2^1747) 0 := propagate (add 428 (c604 s h eq) (add 0 (c517 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c610 : Cut (present s) (2^463) 0 := propagate (add 428 (c604 s h eq) (add 459 (c581 s h eq) (add 0 (c388 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c611 : Cut (present s) 0 (2^1570) := propagate (add 428 (c604 s h eq) (add 679 (c601 s h eq) (add 459 (c581 s h eq) (add 427 (c573 s h eq) (add 1747 (c609 s h eq) (add 0 (c551 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c612 : Cut (present s) 0 (2^697) := propagate (add 553 (c608 s h eq) (add 508 (c15 s h eq) (add 490 (c11 s h eq) (add 607 (c42 s h eq) (add 679 (c601 s h eq) (add 703 (c54 s h eq) (add 499 (c605 s h eq) (add 1282 (c112 s h eq) (add 559 (c34 s h eq) (add 1327 (c114 s h eq) (add 514 (c607 s h eq) (add 511 (c606 s h eq) (add 418 (c582 s h eq) (add 427 (c573 s h eq) (add 535 (c27 s h eq) (add 523 (c22 s h eq) (add 517 (c18 s h eq) (add 463 (c610 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c613 : Cut (present s) 0 0 := propagate (add 697 (c612 s h eq) (add 1570 (c611 s h eq) (add 0 (c510 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
theorem close : False := c613 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch14x20
