module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch14x17
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 14) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 8724557888)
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
private theorem c9 : Cut (present s) (2^405) 0 := oneCut s h eq 405 5253 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^418) 0 := oneCut s h eq 418 5313 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^419) 0 := oneCut s h eq 419 5313 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^423) 0 := oneCut s h eq 423 4386 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^427) 0 := oneCut s h eq 427 5260 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^428) 0 := oneCut s h eq 428 5260 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^429) 0 := oneCut s h eq 429 5253 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^441) 0 := oneCut s h eq 441 5265 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^450) 0 := oneCut s h eq 450 5140 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^459) 0 := oneCut s h eq 459 4386 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^468) 0 := oneCut s h eq 468 4252 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^474) 0 := oneCut s h eq 474 4252 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^489) 0 := oneCut s h eq 489 5410 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^491) 0 := oneCut s h eq 491 5410 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^495) 0 := oneCut s h eq 495 5253 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^498) 0 := oneCut s h eq 498 5410 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^499) 0 := oneCut s h eq 499 5410 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^500) 0 := oneCut s h eq 500 5410 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^501) 0 := oneCut s h eq 501 5410 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^510) 0 := oneCut s h eq 510 5410 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^512) 0 := oneCut s h eq 512 5410 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^516) 0 := oneCut s h eq 516 5148 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^517) 0 := oneCut s h eq 517 5148 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^518) 0 := oneCut s h eq 518 5148 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^519) 0 := oneCut s h eq 519 5253 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^522) 0 := oneCut s h eq 522 5410 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^524) 0 := oneCut s h eq 524 5410 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^531) 0 := oneCut s h eq 531 5265 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^534) 0 := oneCut s h eq 534 5154 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^535) 0 := oneCut s h eq 535 5154 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^536) 0 := oneCut s h eq 536 5154 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^537) 0 := oneCut s h eq 537 5170 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^540) 0 := oneCut s h eq 540 1040 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^546) 0 := oneCut s h eq 546 4150 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^552) 0 := oneCut s h eq 552 5172 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^553) 0 := oneCut s h eq 553 5172 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^554) 0 := oneCut s h eq 554 5172 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^555) 0 := oneCut s h eq 555 5265 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^558) 0 := oneCut s h eq 558 5170 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^559) 0 := oneCut s h eq 559 5170 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^560) 0 := oneCut s h eq 560 5170 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^561) 0 := oneCut s h eq 561 5170 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^564) 0 := oneCut s h eq 564 4156 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^570) 0 := oneCut s h eq 570 4150 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^585) 0 := oneCut s h eq 585 5123 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^594) 0 := oneCut s h eq 594 5442 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^603) 0 := oneCut s h eq 603 4297 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^606) 0 := oneCut s h eq 606 1088 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^607) 0 := oneCut s h eq 607 1088 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^608) 0 := oneCut s h eq 608 1088 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^609) 0 := oneCut s h eq 609 4171 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^612) 0 := oneCut s h eq 612 4386 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^618) 0 := oneCut s h eq 618 1088 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^648) 0 := oneCut s h eq 648 4386 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^654) 0 := oneCut s h eq 654 1088 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^675) 0 := oneCut s h eq 675 5185 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^678) 0 := oneCut s h eq 678 4450 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^679) 0 := oneCut s h eq 679 4450 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^680) 0 := oneCut s h eq 680 4450 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^681) 0 := oneCut s h eq 681 4195 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^699) 0 := oneCut s h eq 699 4297 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^702) 0 := oneCut s h eq 702 4202 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^703) 0 := oneCut s h eq 703 4202 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^704) 0 := oneCut s h eq 704 4202 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^705) 0 := oneCut s h eq 705 4171 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^708) 0 := oneCut s h eq 708 5148 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^720) 0 := oneCut s h eq 720 5680 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^726) 0 := oneCut s h eq 726 4210 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^790) 0 := oneCut s h eq 790 258 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^801) 0 := oneCut s h eq 801 258 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^802) 0 := oneCut s h eq 802 258 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^803) 0 := oneCut s h eq 803 258 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^811) 0 := oneCut s h eq 811 258 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^814) 0 := oneCut s h eq 814 258 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^825) 0 := oneCut s h eq 825 258 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^826) 0 := oneCut s h eq 826 258 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^827) 0 := oneCut s h eq 827 258 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^832) 0 := oneCut s h eq 832 5268 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^833) 0 := oneCut s h eq 833 5268 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^835) 0 := oneCut s h eq 835 258 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^838) 0 := oneCut s h eq 838 258 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^846) 0 := oneCut s h eq 846 258 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^847) 0 := oneCut s h eq 847 258 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^848) 0 := oneCut s h eq 848 258 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^849) 0 := oneCut s h eq 849 258 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^850) 0 := oneCut s h eq 850 258 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^851) 0 := oneCut s h eq 851 258 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^852) 0 := oneCut s h eq 852 1028 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^853) 0 := oneCut s h eq 853 1028 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^854) 0 := oneCut s h eq 854 1028 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^855) 0 := oneCut s h eq 855 1028 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^856) 0 := oneCut s h eq 856 1028 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^857) 0 := oneCut s h eq 857 1028 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^859) 0 := oneCut s h eq 859 258 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^862) 0 := oneCut s h eq 862 258 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^874) 0 := oneCut s h eq 874 258 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^880) 0 := oneCut s h eq 880 5410 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^891) 0 := oneCut s h eq 891 5410 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^893) 0 := oneCut s h eq 893 5410 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^895) 0 := oneCut s h eq 895 258 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^898) 0 := oneCut s h eq 898 258 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^901) 0 := oneCut s h eq 901 5410 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^915) 0 := oneCut s h eq 915 5410 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^916) 0 := oneCut s h eq 916 5410 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^917) 0 := oneCut s h eq 917 5410 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^919) 0 := oneCut s h eq 919 258 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^922) 0 := oneCut s h eq 922 258 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^925) 0 := oneCut s h eq 925 5140 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^928) 0 := oneCut s h eq 928 5172 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^936) 0 := oneCut s h eq 936 5172 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^937) 0 := oneCut s h eq 937 5172 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^938) 0 := oneCut s h eq 938 5172 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^939) 0 := oneCut s h eq 939 5410 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^941) 0 := oneCut s h eq 941 5410 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^943) 0 := oneCut s h eq 943 258 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^946) 0 := oneCut s h eq 946 258 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^949) 0 := oneCut s h eq 949 4156 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^952) 0 := oneCut s h eq 952 4156 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^970) 0 := oneCut s h eq 970 258 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^976) 0 := oneCut s h eq 976 5189 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^987) 0 := oneCut s h eq 987 1088 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^988) 0 := oneCut s h eq 988 1088 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^989) 0 := oneCut s h eq 989 1088 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^991) 0 := oneCut s h eq 991 258 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^994) 0 := oneCut s h eq 994 4171 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^997) 0 := oneCut s h eq 997 5132 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^1000) 0 := oneCut s h eq 1000 4173 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^1012) 0 := oneCut s h eq 1012 5313 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^1013) 0 := oneCut s h eq 1013 5313 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^1015) 0 := oneCut s h eq 1015 258 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^1018) 0 := oneCut s h eq 1018 258 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^1021) 0 := oneCut s h eq 1021 5268 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^1035) 0 := oneCut s h eq 1035 1088 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^1036) 0 := oneCut s h eq 1036 1088 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^1037) 0 := oneCut s h eq 1037 1088 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^1039) 0 := oneCut s h eq 1039 258 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^1042) 0 := oneCut s h eq 1042 4171 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^1045) 0 := oneCut s h eq 1045 4188 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^1060) 0 := oneCut s h eq 1060 4450 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^1081) 0 := oneCut s h eq 1081 4450 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^1084) 0 := oneCut s h eq 1084 4450 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^1105) 0 := oneCut s h eq 1105 4450 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^1108) 0 := oneCut s h eq 1108 4450 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^1233) 0 := oneCut s h eq 1233 258 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^1282) 0 := oneCut s h eq 1282 258 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^1323) 0 := oneCut s h eq 1323 5172 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^1327) 0 := oneCut s h eq 1327 258 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 4386 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 4386 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^1577) 0 := oneCut s h eq 1577 4386 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5644 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5644 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^1599) 0 := oneCut s h eq 1599 4386 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^1600) 0 := oneCut s h eq 1600 4386 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^1601) 0 := oneCut s h eq 1601 4386 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 5172 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 5172 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^1604) 0 := oneCut s h eq 1604 5172 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^1613) 0 := oneCut s h eq 1613 4386 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^1616) 0 := oneCut s h eq 1616 5656 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^1622) 0 := oneCut s h eq 1622 4386 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^1625) 0 := oneCut s h eq 1625 4386 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^1628) 0 := oneCut s h eq 1628 4636 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^1631) 0 := oneCut s h eq 1631 4636 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^1641) 0 := oneCut s h eq 1641 5154 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^1642) 0 := oneCut s h eq 1642 5154 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^1643) 0 := oneCut s h eq 1643 5154 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 5154 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^1651) 0 := oneCut s h eq 1651 5154 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^1652) 0 := oneCut s h eq 1652 5154 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^1653) 0 := oneCut s h eq 1653 5410 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^1654) 0 := oneCut s h eq 1654 5410 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^1655) 0 := oneCut s h eq 1655 5410 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^1664) 0 := oneCut s h eq 1664 5154 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^1667) 0 := oneCut s h eq 1667 5218 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^1670) 0 := oneCut s h eq 1670 5148 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^1676) 0 := oneCut s h eq 1676 5162 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^1679) 0 := oneCut s h eq 1679 5410 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^1685) 0 := oneCut s h eq 1685 5168 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^1688) 0 := oneCut s h eq 1688 4658 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^1691) 0 := oneCut s h eq 1691 4658 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^1694) 0 := oneCut s h eq 1694 4660 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^1697) 0 := oneCut s h eq 1697 4660 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^1700) 0 := oneCut s h eq 1700 4150 (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^1703) 0 := oneCut s h eq 1703 4150 (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 1088 (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 1088 (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^1739) 0 := oneCut s h eq 1739 1088 (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) (2^1743) 0 := oneCut s h eq 1743 4386 (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^1744) 0 := oneCut s h eq 1744 4386 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^1745) 0 := oneCut s h eq 1745 4386 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^1746) 0 := oneCut s h eq 1746 5410 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^1748) 0 := oneCut s h eq 1748 5410 (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 1088 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 1088 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^1751) 0 := oneCut s h eq 1751 1088 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^1757) 0 := oneCut s h eq 1757 4386 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^1760) 0 := oneCut s h eq 1760 1088 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^1763) 0 := oneCut s h eq 1763 4171 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^1766) 0 := oneCut s h eq 1766 4386 (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^1769) 0 := oneCut s h eq 1769 4173 (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^1772) 0 := oneCut s h eq 1772 1032 (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^1775) 0 := oneCut s h eq 1775 4171 (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^1781) 0 := oneCut s h eq 1781 4386 (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) (2^1784) 0 := oneCut s h eq 1784 5218 (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^1787) 0 := oneCut s h eq 1787 1088 (by decide +kernel)
include s h eq in
private theorem c215 : Cut (present s) (2^1790) 0 := oneCut s h eq 1790 4386 (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^1796) 0 := oneCut s h eq 1796 5410 (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^1832) 0 := oneCut s h eq 1832 4450 (by decide +kernel)
include s h eq in
private theorem c218 : Cut (present s) (2^1835) 0 := oneCut s h eq 1835 4195 (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) (2^1838) 0 := oneCut s h eq 1838 5410 (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^1965) 0 := oneCut s h eq 1965 1088 (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 5410 (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^2051) 0 := oneCut s h eq 2051 1088 (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) (2^2060) 0 := oneCut s h eq 2060 5148 (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 258 (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 258 (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 258 (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^2393) 0 := oneCut s h eq 2393 4636 (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^807 ||| 2^809) 0 := pairCut s h eq 807 809 271716402 (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^809 ||| 2^831) 0 := pairCut s h eq 831 809 274862178 (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) (2^809 ||| 2^843) 0 := pairCut s h eq 843 809 274862178 (by decide +kernel)
include s h eq in
private theorem c231 : Cut (present s) (2^809 ||| 2^1011) 0 := pairCut s h eq 1011 809 83892236 (by decide +kernel)
include s h eq in
private theorem c232 : Cut (present s) (2^808 ||| 2^809) 0 := pairCut s h eq 808 809 271716402 (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^809 ||| 2^844) 0 := pairCut s h eq 844 809 274862178 (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) (2^809 ||| 2^892 ||| 2^1032) 0 := manyCut s h eq {809,892,1032} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^809 ||| 2^904) 0 := pairCut s h eq 904 809 67377165 (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) (2^809 ||| 2^940) 0 := pairCut s h eq 940 809 403510832 (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^1032 ||| 2^1033) 0 := pairCut s h eq 1033 1032 4718664 (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^515 ||| 2^845) 0 := pairCut s h eq 515 845 201331810 (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) (2^807 ||| 2^845) 0 := pairCut s h eq 807 845 274862178 (by decide +kernel)
include s h eq in
private theorem c240 : Cut (present s) (2^831 ||| 2^845) 0 := pairCut s h eq 831 845 274862178 (by decide +kernel)
include s h eq in
private theorem c241 : Cut (present s) (2^843 ||| 2^845) 0 := pairCut s h eq 843 845 274862178 (by decide +kernel)
include s h eq in
private theorem c242 : Cut (present s) (2^808 ||| 2^845) 0 := pairCut s h eq 808 845 274862178 (by decide +kernel)
include s h eq in
private theorem c243 : Cut (present s) (2^844 ||| 2^845) 0 := pairCut s h eq 844 845 274862178 (by decide +kernel)
include s h eq in
private theorem c244 : Cut (present s) (2^509 ||| 2^1011) 0 := pairCut s h eq 509 1011 348199234 (by decide +kernel)
include s h eq in
private theorem c245 : Cut (present s) (2^490 ||| 2^1011) 0 := pairCut s h eq 490 1011 339940386 (by decide +kernel)
include s h eq in
private theorem c246 : Cut (present s) (2^508 ||| 2^1011) 0 := pairCut s h eq 508 1011 348199234 (by decide +kernel)
include s h eq in
private theorem c247 : Cut (present s) (2^511 ||| 2^1011) 0 := pairCut s h eq 511 1011 421663778 (by decide +kernel)
include s h eq in
private theorem c248 : Cut (present s) (2^514 ||| 2^845) 0 := pairCut s h eq 514 845 478221410 (by decide +kernel)
include s h eq in
private theorem c249 : Cut (present s) (2^523 ||| 2^1011) 0 := pairCut s h eq 523 1011 421663782 (by decide +kernel)
include s h eq in
private theorem c250 : Cut (present s) (2^417 ||| 2^1011) 0 := pairCut s h eq 417 1011 71310401 (by decide +kernel)
include s h eq in
private theorem c251 : Cut (present s) (2^462 ||| 2^1011) 0 := pairCut s h eq 462 1011 474028097 (by decide +kernel)
include s h eq in
private theorem c252 : Cut (present s) (2^465 ||| 2^1011) 0 := pairCut s h eq 465 1011 71310401 (by decide +kernel)
include s h eq in
private theorem c253 : Cut (present s) (2^507 ||| 2^1011) 0 := pairCut s h eq 507 1011 415308098 (by decide +kernel)
include s h eq in
private theorem c254 : Cut (present s) (2^463 ||| 2^464) 0 := pairCut s h eq 463 464 9437328 (by decide +kernel)
include s h eq in
private theorem c255 : Cut (present s) (2^697 ||| 2^1557) 0 := pairCut s h eq 1557 697 167778504 (by decide +kernel)
include s h eq in
private theorem c256 : Cut (present s) (2^1011 ||| 2^1581) 0 := pairCut s h eq 1581 1011 71308812 (by decide +kernel)
include s h eq in
private theorem c257 : Cut (present s) (2^697 ||| 2^1593) 0 := pairCut s h eq 1593 697 167778504 (by decide +kernel)
include s h eq in
private theorem c258 : Cut (present s) (2^697 ||| 2^1605) 0 := pairCut s h eq 1605 697 167777812 (by decide +kernel)
include s h eq in
private theorem c259 : Cut (present s) (2^697 ||| 2^1558) 0 := pairCut s h eq 1558 697 167778504 (by decide +kernel)
include s h eq in
private theorem c260 : Cut (present s) (2^697 ||| 2^1570) 0 := pairCut s h eq 1570 697 71310920 (by decide +kernel)
include s h eq in
private theorem c261 : Cut (present s) (2^697 ||| 2^1594) 0 := pairCut s h eq 1594 697 167778504 (by decide +kernel)
include s h eq in
private theorem c262 : Cut (present s) (2^697 ||| 2^1606) 0 := pairCut s h eq 1606 697 75503124 (by decide +kernel)
include s h eq in
private theorem c263 : Cut (present s) (2^697 ||| 2^1648) 0 := pairCut s h eq 1648 697 167778504 (by decide +kernel)
include s h eq in
private theorem c264 : Cut (present s) (2^697 ||| 2^1747) 0 := pairCut s h eq 1747 697 71310920 (by decide +kernel)
include s h eq in
private theorem c265 : Cut (present s) (2^1011 ||| 2^1582) 0 := pairCut s h eq 1582 1011 71308812 (by decide +kernel)
include s h eq in
private theorem c266 : Cut (present s) (2^426 ||| 2^463 ||| 2^698) 0 := manyCut s h eq {426,463,698} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c267 : Cut (present s) (2^462 ||| 2^463) 0 := pairCut s h eq 462 463 9437328 (by decide +kernel)
include s h eq in
private theorem c268 : Cut (present s) (2^463 ||| 2^465) 0 := pairCut s h eq 465 463 9437328 (by decide +kernel)
include s h eq in
private theorem c269 : Cut (present s) (2^513 ||| 2^698) 0 := pairCut s h eq 513 698 71309513 (by decide +kernel)
include s h eq in
private theorem c270 : Cut (present s) (2^525 ||| 2^698) 0 := pairCut s h eq 525 698 71309513 (by decide +kernel)
include s h eq in
private theorem c271 : Cut (present s) (2^463 ||| 2^630) 0 := pairCut s h eq 630 463 9437328 (by decide +kernel)
include s h eq in
private theorem c272 : Cut (present s) (2^684 ||| 2^698) 0 := pairCut s h eq 684 698 6291552 (by decide +kernel)
include s h eq in
private theorem c273 : Cut (present s) (2^696 ||| 2^698) 0 := pairCut s h eq 696 698 4718664 (by decide +kernel)
include s h eq in
private theorem c274 : Cut (present s) (2^845 ||| 2^892 ||| 2^1032) 0 := manyCut s h eq {845,892,1032} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c275 : Cut (present s) (2^845 ||| 2^904 ||| 2^1032) 0 := manyCut s h eq {845,904,1032} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c276 : Cut (present s) (2^845 ||| 2^940 ||| 2^1032) 0 := manyCut s h eq {845,940,1032} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c277 : Cut (present s) (2^509 ||| 2^1034) 0 := pairCut s h eq 509 1034 474485889 (by decide +kernel)
include s h eq in
private theorem c278 : Cut (present s) (2^698 ||| 2^1034) 0 := pairCut s h eq 698 1034 4718664 (by decide +kernel)
include s h eq in
private theorem c279 : Cut (present s) (2^490 ||| 2^1034) 0 := pairCut s h eq 490 1034 421663747 (by decide +kernel)
include s h eq in
private theorem c280 : Cut (present s) (2^1034 ||| 2^1559) 0 := pairCut s h eq 1559 1034 491264328 (by decide +kernel)
include s h eq in
private theorem c281 : Cut (present s) (2^464 ||| 2^843 ||| 2^1034) 0 := manyCut s h eq {464,843,1034} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c282 : Cut (present s) (2^1011 ||| 2^1034) 0 := pairCut s h eq 1011 1034 20971840 (by decide +kernel)
include s h eq in
private theorem c283 : Cut (present s) (2^1032 ||| 2^1034) 0 := pairCut s h eq 1032 1034 4718664 (by decide +kernel)
include s h eq in
private theorem c284 : Cut (present s) (2^464 ||| 2^844 ||| 2^1034) 0 := manyCut s h eq {464,844,1034} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c285 : Cut (present s) (2^511 ||| 2^1034) 0 := pairCut s h eq 511 1034 421663778 (by decide +kernel)
include s h eq in
private theorem c286 : Cut (present s) (2^462 ||| 2^464) 0 := pairCut s h eq 462 464 9437328 (by decide +kernel)
include s h eq in
private theorem c287 : Cut (present s) (2^464 ||| 2^465) 0 := pairCut s h eq 465 464 9437328 (by decide +kernel)
include s h eq in
private theorem c288 : Cut (present s) (2^807 ||| 2^808) 0 := pairCut s h eq 808 807 271716402 (by decide +kernel)
include s h eq in
private theorem c289 : Cut (present s) (2^807 ||| 2^892 ||| 2^1034) 0 := manyCut s h eq {807,892,1034} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c290 : Cut (present s) (2^807 ||| 2^904) 0 := pairCut s h eq 904 807 67377165 (by decide +kernel)
include s h eq in
private theorem c291 : Cut (present s) (2^1033 ||| 2^1034) 0 := pairCut s h eq 1033 1034 4718664 (by decide +kernel)
include s h eq in
private theorem c292 : Cut (present s) (2^808 ||| 2^831) 0 := pairCut s h eq 808 831 274862178 (by decide +kernel)
include s h eq in
private theorem c293 : Cut (present s) (2^831 ||| 2^844) 0 := pairCut s h eq 844 831 274862178 (by decide +kernel)
include s h eq in
private theorem c294 : Cut (present s) (2^831 ||| 2^892) 0 := pairCut s h eq 892 831 151001108 (by decide +kernel)
include s h eq in
private theorem c295 : Cut (present s) (2^464 ||| 2^940 ||| 2^1034) 0 := manyCut s h eq {464,940,1034} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c296 : Cut (present s) (2^508 ||| 2^831) 0 := pairCut s h eq 508 831 478222356 (by decide +kernel)
include s h eq in
private theorem c297 : Cut (present s) (2^417 ||| 2^831) 0 := pairCut s h eq 417 831 470095892 (by decide +kernel)
include s h eq in
private theorem c298 : Cut (present s) (2^831 ||| 2^1581) 0 := pairCut s h eq 1581 831 134485576 (by decide +kernel)
include s h eq in
private theorem c299 : Cut (present s) (2^831 ||| 2^1605) 0 := pairCut s h eq 1605 831 1310740 (by decide +kernel)
include s h eq in
private theorem c300 : Cut (present s) (2^523 ||| 2^904) 0 := pairCut s h eq 523 904 67378188 (by decide +kernel)
include s h eq in
private theorem c301 : Cut (present s) (2^697 ||| 2^1034) 0 := pairCut s h eq 697 1034 4718664 (by decide +kernel)
include s h eq in
private theorem c302 : Cut (present s) (2^904 ||| 2^1582) 0 := pairCut s h eq 1582 904 67640332 (by decide +kernel)
include s h eq in
private theorem c303 : Cut (present s) (2^904 ||| 2^1747) 0 := pairCut s h eq 1747 904 354555458 (by decide +kernel)
include s h eq in
private theorem c304 : Cut (present s) (2^426 ||| 2^464 ||| 2^514) 0 := manyCut s h eq {426,464,514} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c305 : Cut (present s) (2^513 ||| 2^514) 0 := pairCut s h eq 513 514 2228258 (by decide +kernel)
include s h eq in
private theorem c306 : Cut (present s) (2^630 ||| 2^831) 0 := pairCut s h eq 630 831 412357730 (by decide +kernel)
include s h eq in
private theorem c307 : Cut (present s) (2^696 ||| 2^1034) 0 := pairCut s h eq 696 1034 4718664 (by decide +kernel)
include s h eq in
private theorem c308 : Cut (present s) (2^514 ||| 2^1580) 0 := pairCut s h eq 1580 514 67639489 (by decide +kernel)
include s h eq in
private theorem c309 : Cut (present s) (2^684 ||| 2^1569) 0 := pairCut s h eq 1569 684 71309460 (by decide +kernel)
include s h eq in
private theorem c310 : Cut (present s) (2^684 ||| 2^1647) 0 := pairCut s h eq 1647 684 201332994 (by decide +kernel)
include s h eq in
private theorem c311 : Cut (present s) (2^684 ||| 2^1570) 0 := pairCut s h eq 1570 684 71309460 (by decide +kernel)
include s h eq in
private theorem c312 : Cut (present s) (2^684 ||| 2^1571) 0 := pairCut s h eq 1571 684 71309460 (by decide +kernel)
include s h eq in
private theorem c313 : Cut (present s) (2^514 ||| 2^684 ||| 2^1583) 0 := manyCut s h eq {514,684,1583} {0,1,3} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c314 : Cut (present s) (2^831 ||| 2^1607) 0 := pairCut s h eq 1607 831 1310740 (by decide +kernel)
include s h eq in
private theorem c315 : Cut (present s) (2^684 ||| 2^1619) 0 := pairCut s h eq 1619 684 71308824 (by decide +kernel)
include s h eq in
private theorem c316 : Cut (present s) (2^684 ||| 2^1649) 0 := pairCut s h eq 1649 684 473176322 (by decide +kernel)
include s h eq in
private theorem c317 : Cut (present s) (2^1034 ||| 2^1661) 0 := pairCut s h eq 1661 1034 474487106 (by decide +kernel)
include s h eq in
private theorem c318 : Cut (present s) (2^684 ||| 2^1673) 0 := pairCut s h eq 1673 684 342627864 (by decide +kernel)
include s h eq in
private theorem c319 : Cut (present s) (2^684 ||| 2^1829) 0 := pairCut s h eq 1829 684 6291552 (by decide +kernel)
include s h eq in
private theorem c320 : Cut (present s) (2^684 ||| 2^1841) 0 := pairCut s h eq 1841 684 4456516 (by decide +kernel)
include s h eq in
private theorem c321 : Cut (present s) (2^1593 ||| 2^1595) 0 := pairCut s h eq 1593 1595 34603536 (by decide +kernel)
include s h eq in
private theorem c322 : Cut (present s) (2^1557 ||| 2^1558 ||| 2^1595) 0 := manyCut s h eq {1557,1558,1595} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c323 : Cut (present s) (2^1594 ||| 2^1595) 0 := pairCut s h eq 1594 1595 34603536 (by decide +kernel)
include s h eq in
private theorem c324 : Cut (present s) (2^684 ||| 2^1648) 0 := pairCut s h eq 1648 684 473176322 (by decide +kernel)
include s h eq in
private theorem c325 : Cut (present s) (2^684 ||| 2^1747) 0 := pairCut s h eq 1747 684 4456516 (by decide +kernel)
include s h eq in
private theorem c326 : Cut (present s) (2^515 ||| 2^807) 0 := pairCut s h eq 807 515 336402530 (by decide +kernel)
include s h eq in
private theorem c327 : Cut (present s) (2^508 ||| 2^515) 0 := pairCut s h eq 508 515 8454273 (by decide +kernel)
include s h eq in
private theorem c328 : Cut (present s) (2^514 ||| 2^515) 0 := pairCut s h eq 514 515 2228258 (by decide +kernel)
include s h eq in
private theorem c329 : Cut (present s) (2^515 ||| 2^523) 0 := pairCut s h eq 523 515 2228258 (by decide +kernel)
include s h eq in
private theorem c330 : Cut (present s) (2^515 ||| 2^1580) 0 := pairCut s h eq 1580 515 67639489 (by decide +kernel)
include s h eq in
private theorem c331 : Cut (present s) (2^463 ||| 2^843 ||| 2^1034) 0 := manyCut s h eq {463,843,1034} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c332 : Cut (present s) (2^426 ||| 2^463 ||| 2^515) 0 := manyCut s h eq {426,463,515} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c333 : Cut (present s) (2^513 ||| 2^515) 0 := pairCut s h eq 513 515 2228258 (by decide +kernel)
include s h eq in
private theorem c334 : Cut (present s) (2^463 ||| 2^940 ||| 2^1034) 0 := manyCut s h eq {463,940,1034} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c335 : Cut (present s) (2^507 ||| 2^831) 0 := pairCut s h eq 507 831 470095892 (by decide +kernel)
include s h eq in
private theorem c336 : Cut (present s) (2^831 ||| 2^1606) 0 := pairCut s h eq 1606 831 1310740 (by decide +kernel)
include s h eq in
private theorem c337 : Cut (present s) (2^525 ||| 2^904) 0 := pairCut s h eq 525 904 277680269 (by decide +kernel)
include s h eq in
private theorem c338 : Cut (present s) (2^515 ||| 2^684 ||| 2^1583) 0 := manyCut s h eq {515,684,1583} {0,1,3} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c339 : Cut (present s) (2^845) (2^1032 ||| 2^1011 ||| 2^831) := propagate (add 1035 (c141 s h eq) (add 915 (c111 s h eq) (add 801 (c78 s h eq) (add 936 (c118 s h eq) (add 1323 (c154 s h eq) (add 939 (c121 s h eq) (add 825 (c83 s h eq) (add 1233 (c152 s h eq) (add 846 (c90 s h eq) (add 987 (c129 s h eq) (add 849 (c93 s h eq) (add 852 (c96 s h eq) (add 855 (c99 s h eq) (add 891 (c106 s h eq) (add 807 (c239 s h eq) (add 843 (c241 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c340 : Cut (present s) 0 (2^1034 ||| 2^1032 ||| 2^1011 ||| 2^831) := propagate (add 1037 (c143 s h eq) (add 917 (c113 s h eq) (add 803 (c80 s h eq) (add 2393 (c227 s h eq) (add 938 (c120 s h eq) (add 941 (c122 s h eq) (add 827 (c85 s h eq) (add 833 (c87 s h eq) (add 2387 (c226 s h eq) (add 848 (c92 s h eq) (add 1013 (c137 s h eq) (add 851 (c95 s h eq) (add 854 (c98 s h eq) (add 989 (c131 s h eq) (add 857 (c101 s h eq) (add 893 (c107 s h eq) (add 1035 (c141 s h eq) (add 915 (c111 s h eq) (add 801 (c78 s h eq) (add 936 (c118 s h eq) (add 1323 (c154 s h eq) (add 939 (c121 s h eq) (add 825 (c83 s h eq) (add 1233 (c152 s h eq) (add 846 (c90 s h eq) (add 987 (c129 s h eq) (add 849 (c93 s h eq) (add 852 (c96 s h eq) (add 855 (c99 s h eq) (add 891 (c106 s h eq) (add 845 (c339 s h eq) (add 809 (c5 s h) (add 807 (c228 s h eq) (add 843 (c230 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c341 : Cut (present s) (2^809 ||| 2^1032) (2^904) := propagate (add 898 (c109 s h eq) (add 901 (c110 s h eq) (add 1036 (c142 s h eq) (add 1039 (c144 s h eq) (add 1042 (c145 s h eq) (add 916 (c112 s h eq) (add 1045 (c146 s h eq) (add 790 (c77 s h eq) (add 919 (c114 s h eq) (add 922 (c115 s h eq) (add 925 (c116 s h eq) (add 928 (c117 s h eq) (add 802 (c79 s h eq) (add 1060 (c147 s h eq) (add 937 (c119 s h eq) (add 2350 (c224 s h eq) (add 811 (c81 s h eq) (add 1327 (c155 s h eq) (add 814 (c82 s h eq) (add 943 (c123 s h eq) (add 946 (c124 s h eq) (add 949 (c125 s h eq) (add 1282 (c153 s h eq) (add 952 (c126 s h eq) (add 1081 (c148 s h eq) (add 826 (c84 s h eq) (add 1084 (c149 s h eq) (add 832 (c86 s h eq) (add 835 (c88 s h eq) (add 2374 (c225 s h eq) (add 838 (c89 s h eq) (add 970 (c127 s h eq) (add 1108 (c151 s h eq) (add 847 (c91 s h eq) (add 976 (c128 s h eq) (add 1105 (c150 s h eq) (add 850 (c94 s h eq) (add 1021 (c140 s h eq) (add 853 (c97 s h eq) (add 856 (c100 s h eq) (add 859 (c102 s h eq) (add 988 (c130 s h eq) (add 862 (c103 s h eq) (add 991 (c132 s h eq) (add 994 (c133 s h eq) (add 997 (c134 s h eq) (add 1000 (c135 s h eq) (add 874 (c104 s h eq) (add 880 (c105 s h eq) (add 1012 (c136 s h eq) (add 1015 (c138 s h eq) (add 1018 (c139 s h eq) (add 895 (c108 s h eq) (add 1033 (c237 s h eq) (add 808 (c232 s h eq) (add 844 (c233 s h eq) (add 940 (c236 s h eq) (add 892 (c234 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c342 : Cut (present s) (2^1032) (2^1034 ||| 2^904) := propagate (add 1037 (c143 s h eq) (add 917 (c113 s h eq) (add 803 (c80 s h eq) (add 2393 (c227 s h eq) (add 938 (c120 s h eq) (add 941 (c122 s h eq) (add 827 (c85 s h eq) (add 833 (c87 s h eq) (add 2387 (c226 s h eq) (add 848 (c92 s h eq) (add 1013 (c137 s h eq) (add 851 (c95 s h eq) (add 854 (c98 s h eq) (add 989 (c131 s h eq) (add 857 (c101 s h eq) (add 893 (c107 s h eq) (add 898 (c109 s h eq) (add 901 (c110 s h eq) (add 1036 (c142 s h eq) (add 1039 (c144 s h eq) (add 1042 (c145 s h eq) (add 916 (c112 s h eq) (add 1045 (c146 s h eq) (add 790 (c77 s h eq) (add 919 (c114 s h eq) (add 922 (c115 s h eq) (add 925 (c116 s h eq) (add 928 (c117 s h eq) (add 802 (c79 s h eq) (add 1060 (c147 s h eq) (add 937 (c119 s h eq) (add 2350 (c224 s h eq) (add 811 (c81 s h eq) (add 1327 (c155 s h eq) (add 814 (c82 s h eq) (add 943 (c123 s h eq) (add 946 (c124 s h eq) (add 949 (c125 s h eq) (add 1282 (c153 s h eq) (add 952 (c126 s h eq) (add 1081 (c148 s h eq) (add 826 (c84 s h eq) (add 1084 (c149 s h eq) (add 832 (c86 s h eq) (add 835 (c88 s h eq) (add 2374 (c225 s h eq) (add 838 (c89 s h eq) (add 970 (c127 s h eq) (add 1108 (c151 s h eq) (add 847 (c91 s h eq) (add 976 (c128 s h eq) (add 1105 (c150 s h eq) (add 850 (c94 s h eq) (add 1021 (c140 s h eq) (add 853 (c97 s h eq) (add 856 (c100 s h eq) (add 859 (c102 s h eq) (add 988 (c130 s h eq) (add 862 (c103 s h eq) (add 991 (c132 s h eq) (add 994 (c133 s h eq) (add 997 (c134 s h eq) (add 1000 (c135 s h eq) (add 874 (c104 s h eq) (add 880 (c105 s h eq) (add 1012 (c136 s h eq) (add 1015 (c138 s h eq) (add 1018 (c139 s h eq) (add 895 (c108 s h eq) (add 1033 (c237 s h eq) (add 809 (c341 s h eq) (add 845 (c5 s h) (add 808 (c242 s h eq) (add 844 (c243 s h eq) (add 892 (c274 s h eq) (add 940 (c276 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c343 : Cut (present s) (2^463) (2^684 ||| 2^515 ||| 2^509 ||| 2^507 ||| 2^465 ||| 2^462 ||| 2^417) := propagate (add 512 (c29 s h eq) (add 518 (c32 s h eq) (add 2060 (c223 s h eq) (add 524 (c35 s h eq) (add 536 (c39 s h eq) (add 419 (c11 s h eq) (add 680 (c67 s h eq) (add 554 (c45 s h eq) (add 428 (c14 s h eq) (add 560 (c49 s h eq) (add 704 (c72 s h eq) (add 2051 (c222 s h eq) (add 608 (c58 s h eq) (add 500 (c26 s h eq) (add 491 (c22 s h eq) (add 516 (c30 s h eq) (add 519 (c33 s h eq) (add 648 (c62 s h eq) (add 522 (c34 s h eq) (add 654 (c63 s h eq) (add 531 (c36 s h eq) (add 405 (c9 s h eq) (add 534 (c37 s h eq) (add 537 (c40 s h eq) (add 540 (c41 s h eq) (add 546 (c42 s h eq) (add 675 (c64 s h eq) (add 1965 (c220 s h eq) (add 1323 (c154 s h eq) (add 678 (c65 s h eq) (add 423 (c12 s h eq) (add 552 (c43 s h eq) (add 681 (c68 s h eq) (add 555 (c46 s h eq) (add 429 (c15 s h eq) (add 558 (c47 s h eq) (add 561 (c50 s h eq) (add 564 (c51 s h eq) (add 441 (c16 s h eq) (add 570 (c52 s h eq) (add 699 (c69 s h eq) (add 702 (c70 s h eq) (add 705 (c73 s h eq) (add 450 (c17 s h eq) (add 708 (c74 s h eq) (add 585 (c53 s h eq) (add 459 (c18 s h eq) (add 1233 (c152 s h eq) (add 720 (c75 s h eq) (add 594 (c54 s h eq) (add 468 (c19 s h eq) (add 726 (c76 s h eq) (add 474 (c20 s h eq) (add 603 (c55 s h eq) (add 606 (c56 s h eq) (add 609 (c59 s h eq) (add 612 (c60 s h eq) (add 489 (c21 s h eq) (add 618 (c61 s h eq) (add 495 (c23 s h eq) (add 498 (c24 s h eq) (add 2037 (c221 s h eq) (add 501 (c27 s h eq) (add 510 (c28 s h eq) (add 464 (c254 s h eq) (add 630 (c271 s h eq) (add 698 (c2 s h) (add 513 (c269 s h eq) (add 525 (c270 s h eq) (add 696 (c273 s h eq) (add 426 (c266 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c344 : Cut (present s) (2^1011) (2^1034 ||| 2^697 ||| 2^684) := propagate (add 1037 (c143 s h eq) (add 917 (c113 s h eq) (add 803 (c80 s h eq) (add 2393 (c227 s h eq) (add 938 (c120 s h eq) (add 941 (c122 s h eq) (add 827 (c85 s h eq) (add 833 (c87 s h eq) (add 2387 (c226 s h eq) (add 848 (c92 s h eq) (add 1013 (c137 s h eq) (add 851 (c95 s h eq) (add 854 (c98 s h eq) (add 989 (c131 s h eq) (add 857 (c101 s h eq) (add 893 (c107 s h eq) (add 517 (c31 s h eq) (add 535 (c38 s h eq) (add 418 (c10 s h eq) (add 679 (c66 s h eq) (add 553 (c44 s h eq) (add 427 (c13 s h eq) (add 1327 (c155 s h eq) (add 559 (c48 s h eq) (add 1282 (c153 s h eq) (add 703 (c71 s h eq) (add 607 (c57 s h eq) (add 499 (c25 s h eq) (add 809 (c231 s h eq) (add 509 (c244 s h eq) (add 490 (c245 s h eq) (add 508 (c246 s h eq) (add 511 (c247 s h eq) (add 523 (c249 s h eq) (add 417 (c250 s h eq) (add 462 (c251 s h eq) (add 465 (c252 s h eq) (add 507 (c253 s h eq) (add 845 (c5 s h) (add 515 (c238 s h eq) (add 463 (c343 s h eq) (add 514 (c248 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c345 : Cut (present s) 0 (2^1034 ||| 2^1032 ||| 2^1011) := propagate (add 893 (c107 s h eq) (add 857 (c101 s h eq) (add 989 (c131 s h eq) (add 854 (c98 s h eq) (add 851 (c95 s h eq) (add 1013 (c137 s h eq) (add 848 (c92 s h eq) (add 2387 (c226 s h eq) (add 833 (c87 s h eq) (add 827 (c85 s h eq) (add 941 (c122 s h eq) (add 938 (c120 s h eq) (add 2393 (c227 s h eq) (add 803 (c80 s h eq) (add 917 (c113 s h eq) (add 1037 (c143 s h eq) (add 831 (c340 s h eq) (add 809 (c229 s h eq) (add 845 (c240 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c346 : Cut (present s) (2^1747) (2^1034 ||| 2^684) := propagate (add 904 (c303 s h eq) (add 697 (c264 s h eq) (add 1032 (c342 s h eq) (add 1011 (c344 s h eq) (add 0 (c345 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c347 : Cut (present s) (2^831 ||| 2^1034) (2^904 ||| 2^697) := propagate (add 898 (c109 s h eq) (add 901 (c110 s h eq) (add 1036 (c142 s h eq) (add 1039 (c144 s h eq) (add 1042 (c145 s h eq) (add 916 (c112 s h eq) (add 1045 (c146 s h eq) (add 790 (c77 s h eq) (add 919 (c114 s h eq) (add 922 (c115 s h eq) (add 925 (c116 s h eq) (add 928 (c117 s h eq) (add 802 (c79 s h eq) (add 1060 (c147 s h eq) (add 937 (c119 s h eq) (add 2350 (c224 s h eq) (add 811 (c81 s h eq) (add 814 (c82 s h eq) (add 943 (c123 s h eq) (add 946 (c124 s h eq) (add 949 (c125 s h eq) (add 952 (c126 s h eq) (add 1081 (c148 s h eq) (add 826 (c84 s h eq) (add 1084 (c149 s h eq) (add 832 (c86 s h eq) (add 835 (c88 s h eq) (add 2374 (c225 s h eq) (add 838 (c89 s h eq) (add 970 (c127 s h eq) (add 1108 (c151 s h eq) (add 847 (c91 s h eq) (add 976 (c128 s h eq) (add 1105 (c150 s h eq) (add 850 (c94 s h eq) (add 1021 (c140 s h eq) (add 853 (c97 s h eq) (add 856 (c100 s h eq) (add 859 (c102 s h eq) (add 988 (c130 s h eq) (add 862 (c103 s h eq) (add 991 (c132 s h eq) (add 994 (c133 s h eq) (add 997 (c134 s h eq) (add 1000 (c135 s h eq) (add 874 (c104 s h eq) (add 880 (c105 s h eq) (add 1012 (c136 s h eq) (add 1015 (c138 s h eq) (add 1018 (c139 s h eq) (add 895 (c108 s h eq) (add 512 (c29 s h eq) (add 518 (c32 s h eq) (add 2060 (c223 s h eq) (add 524 (c35 s h eq) (add 536 (c39 s h eq) (add 419 (c11 s h eq) (add 680 (c67 s h eq) (add 554 (c45 s h eq) (add 428 (c14 s h eq) (add 560 (c49 s h eq) (add 704 (c72 s h eq) (add 2051 (c222 s h eq) (add 608 (c58 s h eq) (add 500 (c26 s h eq) (add 491 (c22 s h eq) (add 517 (c31 s h eq) (add 535 (c38 s h eq) (add 418 (c10 s h eq) (add 679 (c66 s h eq) (add 553 (c44 s h eq) (add 427 (c13 s h eq) (add 1327 (c155 s h eq) (add 559 (c48 s h eq) (add 1282 (c153 s h eq) (add 703 (c71 s h eq) (add 607 (c57 s h eq) (add 499 (c25 s h eq) (add 1033 (c291 s h eq) (add 511 (c285 s h eq) (add 490 (c279 s h eq) (add 698 (c278 s h eq) (add 509 (c277 s h eq) (add 808 (c292 s h eq) (add 844 (c293 s h eq) (add 892 (c294 s h eq) (add 508 (c296 s h eq) (add 940 (c4 s h) (add 464 (c295 s h eq) (add 463 (c334 s h eq) (add 515 (c2 s h) (add 514 (c328 s h eq) (add 523 (c329 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c348 : Cut (present s) (2^515 ||| 2^1034) (2^831 ||| 2^697 ||| 2^523) := propagate (add 1035 (c141 s h eq) (add 915 (c111 s h eq) (add 801 (c78 s h eq) (add 936 (c118 s h eq) (add 1323 (c154 s h eq) (add 939 (c121 s h eq) (add 825 (c83 s h eq) (add 1233 (c152 s h eq) (add 846 (c90 s h eq) (add 987 (c129 s h eq) (add 849 (c93 s h eq) (add 852 (c96 s h eq) (add 855 (c99 s h eq) (add 891 (c106 s h eq) (add 517 (c31 s h eq) (add 535 (c38 s h eq) (add 418 (c10 s h eq) (add 679 (c66 s h eq) (add 553 (c44 s h eq) (add 427 (c13 s h eq) (add 1327 (c155 s h eq) (add 559 (c48 s h eq) (add 1282 (c153 s h eq) (add 703 (c71 s h eq) (add 607 (c57 s h eq) (add 499 (c25 s h eq) (add 511 (c285 s h eq) (add 1032 (c283 s h eq) (add 1011 (c282 s h eq) (add 490 (c279 s h eq) (add 807 (c326 s h eq) (add 508 (c327 s h eq) (add 514 (c328 s h eq) (add 843 (c3 s h) (add 463 (c1 s h) (add 0 (c331 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c349 : Cut (present s) (2^464 ||| 2^1034) (2^904 ||| 2^831) := propagate (add 1035 (c141 s h eq) (add 915 (c111 s h eq) (add 801 (c78 s h eq) (add 936 (c118 s h eq) (add 1323 (c154 s h eq) (add 939 (c121 s h eq) (add 825 (c83 s h eq) (add 1233 (c152 s h eq) (add 846 (c90 s h eq) (add 987 (c129 s h eq) (add 849 (c93 s h eq) (add 852 (c96 s h eq) (add 855 (c99 s h eq) (add 891 (c106 s h eq) (add 898 (c109 s h eq) (add 901 (c110 s h eq) (add 1036 (c142 s h eq) (add 1039 (c144 s h eq) (add 1042 (c145 s h eq) (add 916 (c112 s h eq) (add 1045 (c146 s h eq) (add 790 (c77 s h eq) (add 919 (c114 s h eq) (add 922 (c115 s h eq) (add 925 (c116 s h eq) (add 928 (c117 s h eq) (add 802 (c79 s h eq) (add 1060 (c147 s h eq) (add 937 (c119 s h eq) (add 2350 (c224 s h eq) (add 811 (c81 s h eq) (add 1327 (c155 s h eq) (add 814 (c82 s h eq) (add 943 (c123 s h eq) (add 946 (c124 s h eq) (add 949 (c125 s h eq) (add 1282 (c153 s h eq) (add 952 (c126 s h eq) (add 1081 (c148 s h eq) (add 826 (c84 s h eq) (add 1084 (c149 s h eq) (add 832 (c86 s h eq) (add 835 (c88 s h eq) (add 2374 (c225 s h eq) (add 838 (c89 s h eq) (add 970 (c127 s h eq) (add 1108 (c151 s h eq) (add 847 (c91 s h eq) (add 976 (c128 s h eq) (add 1105 (c150 s h eq) (add 850 (c94 s h eq) (add 1021 (c140 s h eq) (add 853 (c97 s h eq) (add 856 (c100 s h eq) (add 859 (c102 s h eq) (add 988 (c130 s h eq) (add 862 (c103 s h eq) (add 991 (c132 s h eq) (add 994 (c133 s h eq) (add 997 (c134 s h eq) (add 1000 (c135 s h eq) (add 874 (c104 s h eq) (add 880 (c105 s h eq) (add 1012 (c136 s h eq) (add 1015 (c138 s h eq) (add 1018 (c139 s h eq) (add 895 (c108 s h eq) (add 1033 (c291 s h eq) (add 1032 (c283 s h eq) (add 1011 (c282 s h eq) (add 843 (c281 s h eq) (add 844 (c284 s h eq) (add 940 (c295 s h eq) (add 807 (c3 s h) (add 808 (c288 s h eq) (add 892 (c289 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c350 : Cut (present s) (2^1747) (2^684) := propagate (add 512 (c29 s h eq) (add 518 (c32 s h eq) (add 2060 (c223 s h eq) (add 524 (c35 s h eq) (add 536 (c39 s h eq) (add 419 (c11 s h eq) (add 680 (c67 s h eq) (add 554 (c45 s h eq) (add 428 (c14 s h eq) (add 560 (c49 s h eq) (add 704 (c72 s h eq) (add 2051 (c222 s h eq) (add 608 (c58 s h eq) (add 500 (c26 s h eq) (add 491 (c22 s h eq) (add 697 (c264 s h eq) (add 904 (c303 s h eq) (add 1034 (c346 s h eq) (add 509 (c277 s h eq) (add 698 (c278 s h eq) (add 831 (c347 s h eq) (add 464 (c349 s h eq) (add 515 (c2 s h) (add 523 (c329 s h eq) (add 0 (c348 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c351 : Cut (present s) (2^1034) (2^904) := propagate (add 512 (c29 s h eq) (add 518 (c32 s h eq) (add 2060 (c223 s h eq) (add 524 (c35 s h eq) (add 536 (c39 s h eq) (add 419 (c11 s h eq) (add 680 (c67 s h eq) (add 554 (c45 s h eq) (add 428 (c14 s h eq) (add 560 (c49 s h eq) (add 704 (c72 s h eq) (add 2051 (c222 s h eq) (add 608 (c58 s h eq) (add 500 (c26 s h eq) (add 491 (c22 s h eq) (add 697 (c301 s h eq) (add 698 (c278 s h eq) (add 509 (c277 s h eq) (add 831 (c347 s h eq) (add 464 (c349 s h eq) (add 515 (c2 s h) (add 523 (c329 s h eq) (add 0 (c348 s h eq) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c352 : Cut (present s) (2^1034) (2^831) := propagate (add 1035 (c141 s h eq) (add 915 (c111 s h eq) (add 801 (c78 s h eq) (add 936 (c118 s h eq) (add 1323 (c154 s h eq) (add 939 (c121 s h eq) (add 825 (c83 s h eq) (add 1233 (c152 s h eq) (add 846 (c90 s h eq) (add 987 (c129 s h eq) (add 849 (c93 s h eq) (add 852 (c96 s h eq) (add 855 (c99 s h eq) (add 891 (c106 s h eq) (add 512 (c29 s h eq) (add 518 (c32 s h eq) (add 2060 (c223 s h eq) (add 524 (c35 s h eq) (add 536 (c39 s h eq) (add 419 (c11 s h eq) (add 680 (c67 s h eq) (add 554 (c45 s h eq) (add 428 (c14 s h eq) (add 560 (c49 s h eq) (add 704 (c72 s h eq) (add 2051 (c222 s h eq) (add 608 (c58 s h eq) (add 500 (c26 s h eq) (add 491 (c22 s h eq) (add 904 (c351 s h eq) (add 523 (c300 s h eq) (add 807 (c290 s h eq) (add 697 (c301 s h eq) (add 1032 (c283 s h eq) (add 1011 (c282 s h eq) (add 698 (c278 s h eq) (add 509 (c277 s h eq) (add 843 (c3 s h) (add 515 (c348 s h eq) (add 464 (c281 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c353 : Cut (present s) (2^464 ||| 2^1034) (2^684) := propagate (add 517 (c31 s h eq) (add 535 (c38 s h eq) (add 418 (c10 s h eq) (add 679 (c66 s h eq) (add 553 (c44 s h eq) (add 427 (c13 s h eq) (add 1327 (c155 s h eq) (add 559 (c48 s h eq) (add 1282 (c153 s h eq) (add 703 (c71 s h eq) (add 607 (c57 s h eq) (add 499 (c25 s h eq) (add 516 (c30 s h eq) (add 519 (c33 s h eq) (add 648 (c62 s h eq) (add 522 (c34 s h eq) (add 654 (c63 s h eq) (add 531 (c36 s h eq) (add 405 (c9 s h eq) (add 534 (c37 s h eq) (add 537 (c40 s h eq) (add 540 (c41 s h eq) (add 546 (c42 s h eq) (add 675 (c64 s h eq) (add 1965 (c220 s h eq) (add 1323 (c154 s h eq) (add 678 (c65 s h eq) (add 423 (c12 s h eq) (add 552 (c43 s h eq) (add 681 (c68 s h eq) (add 555 (c46 s h eq) (add 429 (c15 s h eq) (add 558 (c47 s h eq) (add 561 (c50 s h eq) (add 564 (c51 s h eq) (add 441 (c16 s h eq) (add 570 (c52 s h eq) (add 699 (c69 s h eq) (add 702 (c70 s h eq) (add 705 (c73 s h eq) (add 450 (c17 s h eq) (add 708 (c74 s h eq) (add 585 (c53 s h eq) (add 459 (c18 s h eq) (add 1233 (c152 s h eq) (add 720 (c75 s h eq) (add 594 (c54 s h eq) (add 468 (c19 s h eq) (add 726 (c76 s h eq) (add 474 (c20 s h eq) (add 603 (c55 s h eq) (add 606 (c56 s h eq) (add 609 (c59 s h eq) (add 612 (c60 s h eq) (add 489 (c21 s h eq) (add 618 (c61 s h eq) (add 495 (c23 s h eq) (add 498 (c24 s h eq) (add 2037 (c221 s h eq) (add 501 (c27 s h eq) (add 510 (c28 s h eq) (add 831 (c352 s h eq) (add 507 (c335 s h eq) (add 630 (c306 s h eq) (add 417 (c297 s h eq) (add 508 (c296 s h eq) (add 904 (c351 s h eq) (add 525 (c337 s h eq) (add 523 (c300 s h eq) (add 696 (c307 s h eq) (add 697 (c301 s h eq) (add 511 (c285 s h eq) (add 490 (c279 s h eq) (add 463 (c254 s h eq) (add 462 (c286 s h eq) (add 465 (c287 s h eq) (add 514 (c1 s h) (add 426 (c304 s h eq) (add 513 (c305 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c354 : Cut (present s) (2^1034) (2^684) := propagate (add 512 (c29 s h eq) (add 518 (c32 s h eq) (add 2060 (c223 s h eq) (add 524 (c35 s h eq) (add 536 (c39 s h eq) (add 419 (c11 s h eq) (add 680 (c67 s h eq) (add 554 (c45 s h eq) (add 428 (c14 s h eq) (add 560 (c49 s h eq) (add 704 (c72 s h eq) (add 2051 (c222 s h eq) (add 608 (c58 s h eq) (add 500 (c26 s h eq) (add 491 (c22 s h eq) (add 517 (c31 s h eq) (add 535 (c38 s h eq) (add 418 (c10 s h eq) (add 679 (c66 s h eq) (add 553 (c44 s h eq) (add 427 (c13 s h eq) (add 1327 (c155 s h eq) (add 559 (c48 s h eq) (add 1282 (c153 s h eq) (add 703 (c71 s h eq) (add 607 (c57 s h eq) (add 499 (c25 s h eq) (add 516 (c30 s h eq) (add 519 (c33 s h eq) (add 648 (c62 s h eq) (add 522 (c34 s h eq) (add 654 (c63 s h eq) (add 531 (c36 s h eq) (add 405 (c9 s h eq) (add 534 (c37 s h eq) (add 537 (c40 s h eq) (add 540 (c41 s h eq) (add 546 (c42 s h eq) (add 675 (c64 s h eq) (add 1965 (c220 s h eq) (add 1323 (c154 s h eq) (add 678 (c65 s h eq) (add 423 (c12 s h eq) (add 552 (c43 s h eq) (add 681 (c68 s h eq) (add 555 (c46 s h eq) (add 429 (c15 s h eq) (add 558 (c47 s h eq) (add 561 (c50 s h eq) (add 564 (c51 s h eq) (add 441 (c16 s h eq) (add 570 (c52 s h eq) (add 699 (c69 s h eq) (add 702 (c70 s h eq) (add 705 (c73 s h eq) (add 450 (c17 s h eq) (add 708 (c74 s h eq) (add 585 (c53 s h eq) (add 459 (c18 s h eq) (add 1233 (c152 s h eq) (add 720 (c75 s h eq) (add 594 (c54 s h eq) (add 468 (c19 s h eq) (add 726 (c76 s h eq) (add 474 (c20 s h eq) (add 603 (c55 s h eq) (add 606 (c56 s h eq) (add 609 (c59 s h eq) (add 612 (c60 s h eq) (add 489 (c21 s h eq) (add 618 (c61 s h eq) (add 495 (c23 s h eq) (add 498 (c24 s h eq) (add 2037 (c221 s h eq) (add 501 (c27 s h eq) (add 510 (c28 s h eq) (add 509 (c277 s h eq) (add 698 (c278 s h eq) (add 490 (c279 s h eq) (add 511 (c285 s h eq) (add 697 (c301 s h eq) (add 696 (c307 s h eq) (add 904 (c351 s h eq) (add 523 (c300 s h eq) (add 525 (c337 s h eq) (add 831 (c352 s h eq) (add 508 (c296 s h eq) (add 417 (c297 s h eq) (add 630 (c306 s h eq) (add 507 (c335 s h eq) (add 464 (c353 s h eq) (add 515 (c2 s h) (add 514 (c328 s h eq) (add 513 (c333 s h eq) (add 463 (c1 s h) (add 462 (c267 s h eq) (add 465 (c268 s h eq) (add 426 (c332 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c355 : Cut (present s) (2^1032) (2^1034) := propagate (add 893 (c107 s h eq) (add 857 (c101 s h eq) (add 989 (c131 s h eq) (add 854 (c98 s h eq) (add 851 (c95 s h eq) (add 1013 (c137 s h eq) (add 848 (c92 s h eq) (add 2387 (c226 s h eq) (add 833 (c87 s h eq) (add 827 (c85 s h eq) (add 941 (c122 s h eq) (add 938 (c120 s h eq) (add 2393 (c227 s h eq) (add 803 (c80 s h eq) (add 917 (c113 s h eq) (add 1037 (c143 s h eq) (add 904 (c342 s h eq) (add 809 (c235 s h eq) (add 845 (c275 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c356 : Cut (present s) 0 (2^684) := propagate (add 1576 (c157 s h eq) (add 1579 (c160 s h eq) (add 2350 (c224 s h eq) (add 1600 (c162 s h eq) (add 1603 (c165 s h eq) (add 2374 (c225 s h eq) (add 1738 (c195 s h eq) (add 1744 (c198 s h eq) (add 1750 (c203 s h eq) (add 1654 (c180 s h eq) (add 1642 (c174 s h eq) (add 1651 (c177 s h eq) (add 1747 (c350 s h eq) (add 1034 (c354 s h eq) (add 1032 (c355 s h eq) (add 1011 (c345 s h eq) (add 1582 (c265 s h eq) (add 697 (c344 s h eq) (add 1558 (c259 s h eq) (add 1570 (c260 s h eq) (add 1594 (c261 s h eq) (add 1606 (c262 s h eq) (add 1648 (c263 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c357 : Cut (present s) (2^698) 0 := propagate (add 684 (c356 s h eq) (add 0 (c272 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c358 : Cut (present s) (2^1569) 0 := propagate (add 684 (c356 s h eq) (add 0 (c309 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c359 : Cut (present s) (2^1647) 0 := propagate (add 684 (c356 s h eq) (add 0 (c310 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c360 : Cut (present s) (2^1570) 0 := propagate (add 684 (c356 s h eq) (add 0 (c311 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c361 : Cut (present s) (2^1571) 0 := propagate (add 684 (c356 s h eq) (add 0 (c312 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c362 : Cut (present s) (2^1619) 0 := propagate (add 684 (c356 s h eq) (add 0 (c315 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c363 : Cut (present s) (2^1649) 0 := propagate (add 684 (c356 s h eq) (add 0 (c316 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c364 : Cut (present s) (2^1673) 0 := propagate (add 684 (c356 s h eq) (add 0 (c318 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c365 : Cut (present s) (2^1829) 0 := propagate (add 684 (c356 s h eq) (add 0 (c319 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c366 : Cut (present s) (2^1841) 0 := propagate (add 684 (c356 s h eq) (add 0 (c320 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c367 : Cut (present s) (2^1648) 0 := propagate (add 684 (c356 s h eq) (add 0 (c324 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c368 : Cut (present s) (2^1747) 0 := propagate (add 684 (c356 s h eq) (add 0 (c325 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c369 : Cut (present s) 0 (2^1034 ||| 2^1032) := propagate (add 1650 (c176 s h eq) (add 1653 (c179 s h eq) (add 1641 (c173 s h eq) (add 1749 (c202 s h eq) (add 1746 (c200 s h eq) (add 1743 (c197 s h eq) (add 1737 (c194 s h eq) (add 2037 (c221 s h eq) (add 1602 (c164 s h eq) (add 1599 (c161 s h eq) (add 1569 (c358 s h eq) (add 1647 (c359 s h eq) (add 1965 (c220 s h eq) (add 1578 (c159 s h eq) (add 1575 (c156 s h eq) (add 499 (c25 s h eq) (add 607 (c57 s h eq) (add 703 (c71 s h eq) (add 1282 (c153 s h eq) (add 559 (c48 s h eq) (add 1327 (c155 s h eq) (add 427 (c13 s h eq) (add 553 (c44 s h eq) (add 679 (c66 s h eq) (add 418 (c10 s h eq) (add 535 (c38 s h eq) (add 517 (c31 s h eq) (add 491 (c22 s h eq) (add 500 (c26 s h eq) (add 608 (c58 s h eq) (add 2051 (c222 s h eq) (add 704 (c72 s h eq) (add 698 (c357 s h eq) (add 560 (c49 s h eq) (add 428 (c14 s h eq) (add 554 (c45 s h eq) (add 680 (c67 s h eq) (add 419 (c11 s h eq) (add 536 (c39 s h eq) (add 524 (c35 s h eq) (add 2060 (c223 s h eq) (add 518 (c32 s h eq) (add 512 (c29 s h eq) (add 893 (c107 s h eq) (add 857 (c101 s h eq) (add 989 (c131 s h eq) (add 854 (c98 s h eq) (add 851 (c95 s h eq) (add 1013 (c137 s h eq) (add 848 (c92 s h eq) (add 2387 (c226 s h eq) (add 833 (c87 s h eq) (add 827 (c85 s h eq) (add 941 (c122 s h eq) (add 938 (c120 s h eq) (add 2393 (c227 s h eq) (add 803 (c80 s h eq) (add 917 (c113 s h eq) (add 1037 (c143 s h eq) (add 1011 (c345 s h eq) (add 809 (c231 s h eq) (add 509 (c244 s h eq) (add 490 (c245 s h eq) (add 508 (c246 s h eq) (add 511 (c247 s h eq) (add 523 (c249 s h eq) (add 1581 (c256 s h eq) (add 845 (c5 s h) (add 515 (c238 s h eq) (add 514 (c248 s h eq) (add 464 (c2 s h) (add 463 (c254 s h eq) (add 697 (c1 s h) (add 1557 (c255 s h eq) (add 1593 (c257 s h eq) (add 1605 (c258 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c370 : Cut (present s) 0 (2^1034) := propagate (add 1032 (c355 s h eq) (add 0 (c369 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c371 : Cut (present s) (2^509) 0 := propagate (add 1034 (c370 s h eq) (add 0 (c277 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c372 : Cut (present s) (2^490) 0 := propagate (add 1034 (c370 s h eq) (add 0 (c279 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c373 : Cut (present s) (2^1559) 0 := propagate (add 1034 (c370 s h eq) (add 0 (c280 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c374 : Cut (present s) (2^511) 0 := propagate (add 1034 (c370 s h eq) (add 0 (c285 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c375 : Cut (present s) (2^697) 0 := propagate (add 1034 (c370 s h eq) (add 0 (c301 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c376 : Cut (present s) (2^1661) 0 := propagate (add 1034 (c370 s h eq) (add 0 (c317 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c377 : Cut (present s) 0 (2^904) := propagate (add 1034 (c370 s h eq) (add 0 (c351 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c378 : Cut (present s) 0 (2^831) := propagate (add 1034 (c370 s h eq) (add 0 (c352 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c379 : Cut (present s) (2^523) 0 := propagate (add 904 (c377 s h eq) (add 0 (c300 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c380 : Cut (present s) (2^1582) 0 := propagate (add 904 (c377 s h eq) (add 0 (c302 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c381 : Cut (present s) (2^508) 0 := propagate (add 831 (c378 s h eq) (add 0 (c296 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c382 : Cut (present s) (2^1581) 0 := propagate (add 831 (c378 s h eq) (add 0 (c298 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c383 : Cut (present s) (2^1605) 0 := propagate (add 831 (c378 s h eq) (add 0 (c299 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c384 : Cut (present s) (2^1607) 0 := propagate (add 831 (c378 s h eq) (add 0 (c314 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c385 : Cut (present s) (2^1606) 0 := propagate (add 831 (c378 s h eq) (add 0 (c336 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c386 : Cut (present s) (2^1595) 0 := propagate (add 1581 (c382 s h eq) (add 1605 (c383 s h eq) (add 1575 (c156 s h eq) (add 1578 (c159 s h eq) (add 1965 (c220 s h eq) (add 1647 (c359 s h eq) (add 1569 (c358 s h eq) (add 1599 (c161 s h eq) (add 1602 (c164 s h eq) (add 2037 (c221 s h eq) (add 1737 (c194 s h eq) (add 1743 (c197 s h eq) (add 1746 (c200 s h eq) (add 1749 (c202 s h eq) (add 1641 (c173 s h eq) (add 1653 (c179 s h eq) (add 1650 (c176 s h eq) (add 1582 (c380 s h eq) (add 1606 (c385 s h eq) (add 1576 (c157 s h eq) (add 1579 (c160 s h eq) (add 2350 (c224 s h eq) (add 1648 (c367 s h eq) (add 1570 (c360 s h eq) (add 1600 (c162 s h eq) (add 1603 (c165 s h eq) (add 1747 (c368 s h eq) (add 2374 (c225 s h eq) (add 1738 (c195 s h eq) (add 1744 (c198 s h eq) (add 1750 (c203 s h eq) (add 1654 (c180 s h eq) (add 1642 (c174 s h eq) (add 1651 (c177 s h eq) (add 1593 (c321 s h eq) (add 1594 (c323 s h eq) (add 1557 (c6 s h) (add 1558 (c7 s h) (add 0 (c322 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c387 : Cut (present s) (2^514) 0 := propagate (add 684 (c356 s h eq) (add 1664 (c182 s h eq) (add 1667 (c183 s h eq) (add 1796 (c216 s h eq) (add 1670 (c184 s h eq) (add 1571 (c361 s h eq) (add 2060 (c223 s h eq) (add 1676 (c185 s h eq) (add 1679 (c186 s h eq) (add 1685 (c187 s h eq) (add 1559 (c373 s h eq) (add 1688 (c188 s h eq) (add 1691 (c189 s h eq) (add 1694 (c190 s h eq) (add 1697 (c191 s h eq) (add 1595 (c386 s h eq) (add 1700 (c192 s h eq) (add 1829 (c365 s h eq) (add 1703 (c193 s h eq) (add 1832 (c217 s h eq) (add 1577 (c158 s h eq) (add 1835 (c218 s h eq) (add 1607 (c384 s h eq) (add 1838 (c219 s h eq) (add 1673 (c364 s h eq) (add 1841 (c366 s h eq) (add 1619 (c362 s h eq) (add 1601 (c163 s h eq) (add 1604 (c166 s h eq) (add 1649 (c363 s h eq) (add 1739 (c196 s h eq) (add 1613 (c167 s h eq) (add 2387 (c226 s h eq) (add 1616 (c168 s h eq) (add 1745 (c199 s h eq) (add 2051 (c222 s h eq) (add 1661 (c376 s h eq) (add 1748 (c201 s h eq) (add 1622 (c169 s h eq) (add 1751 (c204 s h eq) (add 2393 (c227 s h eq) (add 1625 (c170 s h eq) (add 1628 (c171 s h eq) (add 1757 (c205 s h eq) (add 1631 (c172 s h eq) (add 1760 (c206 s h eq) (add 1763 (c207 s h eq) (add 1766 (c208 s h eq) (add 1769 (c209 s h eq) (add 1643 (c175 s h eq) (add 1772 (c210 s h eq) (add 1775 (c211 s h eq) (add 1790 (c215 s h eq) (add 1652 (c178 s h eq) (add 1781 (c212 s h eq) (add 1655 (c181 s h eq) (add 1784 (c213 s h eq) (add 1787 (c214 s h eq) (add 1580 (c308 s h eq) (add 1583 (c313 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c388 : Cut (present s) 0 (2^463) := propagate (add 514 (c387 s h eq) (add 499 (c25 s h eq) (add 490 (c372 s h eq) (add 607 (c57 s h eq) (add 511 (c374 s h eq) (add 703 (c71 s h eq) (add 508 (c381 s h eq) (add 1282 (c153 s h eq) (add 559 (c48 s h eq) (add 1327 (c155 s h eq) (add 427 (c13 s h eq) (add 553 (c44 s h eq) (add 679 (c66 s h eq) (add 418 (c10 s h eq) (add 535 (c38 s h eq) (add 697 (c375 s h eq) (add 517 (c31 s h eq) (add 523 (c379 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c389 : Cut (present s) (2^464) 0 := propagate (add 463 (c388 s h eq) (add 0 (c254 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c390 : Cut (present s) 0 (2^515) := propagate (add 464 (c389 s h eq) (add 491 (c22 s h eq) (add 500 (c26 s h eq) (add 608 (c58 s h eq) (add 2051 (c222 s h eq) (add 704 (c72 s h eq) (add 698 (c357 s h eq) (add 560 (c49 s h eq) (add 428 (c14 s h eq) (add 554 (c45 s h eq) (add 680 (c67 s h eq) (add 419 (c11 s h eq) (add 536 (c39 s h eq) (add 524 (c35 s h eq) (add 2060 (c223 s h eq) (add 518 (c32 s h eq) (add 509 (c371 s h eq) (add 512 (c29 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c391 : Cut (present s) (2^1580) 0 := propagate (add 515 (c390 s h eq) (add 0 (c330 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c392 : Cut (present s) (2^1583) 0 := propagate (add 515 (c390 s h eq) (add 684 (c356 s h eq) (add 0 (c338 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c393 : Cut (present s) 0 0 := propagate (add 1580 (c391 s h eq) (add 1583 (c392 s h eq) (add 1787 (c214 s h eq) (add 1784 (c213 s h eq) (add 1655 (c181 s h eq) (add 1781 (c212 s h eq) (add 1652 (c178 s h eq) (add 1790 (c215 s h eq) (add 1775 (c211 s h eq) (add 1772 (c210 s h eq) (add 1643 (c175 s h eq) (add 1769 (c209 s h eq) (add 1766 (c208 s h eq) (add 1763 (c207 s h eq) (add 1760 (c206 s h eq) (add 1631 (c172 s h eq) (add 1757 (c205 s h eq) (add 1628 (c171 s h eq) (add 1625 (c170 s h eq) (add 2393 (c227 s h eq) (add 1751 (c204 s h eq) (add 1622 (c169 s h eq) (add 1748 (c201 s h eq) (add 1661 (c376 s h eq) (add 2051 (c222 s h eq) (add 1745 (c199 s h eq) (add 1616 (c168 s h eq) (add 2387 (c226 s h eq) (add 1613 (c167 s h eq) (add 1739 (c196 s h eq) (add 1649 (c363 s h eq) (add 1604 (c166 s h eq) (add 1601 (c163 s h eq) (add 1619 (c362 s h eq) (add 1841 (c366 s h eq) (add 1673 (c364 s h eq) (add 1838 (c219 s h eq) (add 1607 (c384 s h eq) (add 1835 (c218 s h eq) (add 1577 (c158 s h eq) (add 1832 (c217 s h eq) (add 1703 (c193 s h eq) (add 1829 (c365 s h eq) (add 1700 (c192 s h eq) (add 1595 (c386 s h eq) (add 1697 (c191 s h eq) (add 1694 (c190 s h eq) (add 1691 (c189 s h eq) (add 1688 (c188 s h eq) (add 1559 (c373 s h eq) (add 1685 (c187 s h eq) (add 1679 (c186 s h eq) (add 1676 (c185 s h eq) (add 2060 (c223 s h eq) (add 1571 (c361 s h eq) (add 1670 (c184 s h eq) (add 1796 (c216 s h eq) (add 1667 (c183 s h eq) (add 1664 (c182 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
theorem close : False := c393 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch14x17
