module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch9x80
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 9) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 2199057999904)
include s h in
private theorem c0 : Cut (present s) 0 15779788120757383844621291071348816036994248260700139777295192527853858839424596420812178051051903871893237115014106378950480204051156379788566522798819055524300045914365007432489913604819166404089455995326630369728409317445734637586573115589277401263480315585151501927677799831025329469354081065642373008635808742051928557905075175412631919860518058569035753414479641644694210400065571697342964674687648111437918425812143351116545693941689760997169231740067427606177164548133614964473669725971584497156501064306075967427967660512052979675536767722750099351264800242567912889922540296145076136587389919618316369920 := fullCut s h 0 0 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 45195254643857844452391522552056186625577606347100238851651090198334737047605512822775010547367720684817863232302911182932782907548852314508285640124427901619847928352274073680486718365629736091473054204894415921552031744 := fullCut s h 0 1 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 2498408715256455963624977390373183913343973118844897283770580842767227576992086737314007760941887115861260288993892444071539451475575328872069762173263475132772251941246198444041236465310213886999118204174630160877655253787432000560614603771752922319636443782582299732949876285459964572401158191351185161022351291158000794389700685931283829311109077293316218890693336582744868545244440152812206440353303154353233105317853927040348996269012152341066839540295580972013826714813733963978571044768883295709406265151298319937753194595039381758420146587525518068881548525877368488086223248461239824735412117431632466921044254467817472 := fullCut s h 0 2 (by decide +kernel)
include s h in
private theorem c3 : Cut (present s) 0 131661808029361064474122541992202249544316172470474290896938957889657411706431738059855987100606116738608709863898114516322696806682779725395040361126073989754846342223650752839934282507553095228819445591564242224229100999549808158043220482537489286899542806927109262299798576702052364647531326323060875437512721666750074735365806697524459192563914773873444570420147733289826848369892651509013842153766576752855030269846329644551510133269480221823134506565695331773597920815807191337697471770647548745556953520105366099346246695311361485017241865832713835991318514739586318160181882133632482158152100707208119821461367600977005901184369820794129080159199504493111894532035918488963787209156255670274503999488 := fullCut s h 1 0 (by decide +kernel)
include s h in
private theorem c4 : Cut (present s) 0 98521061380535406738371357960340798550671679490072019840614393003574840954990572617487597269042883013256254278833738007996886158899600264931972355904199847965759265535618950366668985056050173183329079519440045546898027242240292814291981702708475088280327590080361859630586416438882637864541550706720105554919191997874908775180859349604139829031061276449704651707797390240288283690571014377277502754983443609056493086349331936519463699933526416831148440371978533723858267968237644126232623467861980673534670538747497605673557392086076687244980515937118103968948989311471274089201083731664943094285910663692634846352235572413522561005694427595308064407336398282199490592266321704463090479125165874927129227915939760494347610202271657030734355306907662255390720 := fullCut s h 1 1 (by decide +kernel)
include s h in
private theorem c5 : Cut (present s) 0 10186838987765750707754188332899868896534594010820570347334808676790870546506859877557660382939169741652985159170242601057920147554425464807391365520232400497144850268409267637610751994690196346874700281081845792809752087475582814007110906137563850442196504580101429234160994457098153801980628485908699059932222643480484167128746179065740503068240190226160825468516506988781920298141294872572150937741991182272861927573186775402274098181889696037472756370705198008016170119697457119109338202706265046566464457621478637509382659718211751786627190392643090452069423092731961300214824677829315406575564005406521038873790046590664821034036131255349729922537046910375290692712416572389530144009454819220276780066369498672668918142394695680 := fullCut s h 1 2 (by decide +kernel)
include s h in
private theorem c6 : Cut (present s) 0 131661808029361064474122541992202249544316172470474290896938957889657411706431738059855987100621896526729467247742735807394045622719773973655740500903369182282700201063075349260746496757744702557223539560238878943788777605243547517133491490249863081367485816316075004353758780298009296947450610509398675120787982325680672194292869173059050965025353837387839832379189032911252743597053915697949673816782326298261859265006729274213217034120042049446588865825168210288898541652614811056087406568983409097113231778859170089310330059118614777387484047318704512841436875308326567342664116121697026263523536489630775015428199168659410272636528989843672088965346111959357445180450935888767355552628058004100179034112 := fullCut s h 2 0 (by decide +kernel)
include s h in
private theorem c7 : Cut (present s) 0 98521061380535406738371357960340798550671679490072019840614393003574840954990572617487597269042883013256254278833738007996886158899600264931972355904199847965759265535618950366668985056050173183329079519440045546898027242240292814364379982115388109994034911141043078023389701604841241273511377816197992840846141199344151715760841625135931488687443298788331745410480359965930964669290905006019898672479302096576555813348912737650977423052216283550934897323544753077663507672410882050387342461218642769089890072777999720205690748781264395396629197217640046922840710918057480392349265974005319190590502967126906817502888240060430185583160445604818081509846575278809257474034546108547043098819329797541220238765217398837376015017668055968500959158842121978380288 := fullCut s h 2 1 (by decide +kernel)
include s h in
private theorem c8 : Cut (present s) 0 10186838987765750707754188332899868896534594010820570347334808676790870546506859877557660382939169741652987657578957857513883772531815837991304709493351245394428620849252034865199236031520090367944451830617166417304117639774033321095129195894357958168529114086297968025576135891457547215202430999872918915129678809702796089626627390617037278498985189913297651280748403864987941982961815249351294879003232029476352252324542532053850457262760798557053770681657885409115408653307077741938879131161530088396104925986642789628386359958900463272788569132333283841555956427245185393965663629916198748017487899677194593639236978344203759889052082635026382683071713781205586572123545054407325980241736435516532168373864449591896755317155823616 := fullCut s h 2 2 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^405) 0 := oneCut s h eq 405 5251 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^426) 0 := oneCut s h eq 426 5134 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^441) 0 := oneCut s h eq 441 4452 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^450) 0 := oneCut s h eq 450 5146 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^451) 0 := oneCut s h eq 451 5146 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^452) 0 := oneCut s h eq 452 5146 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^453) 0 := oneCut s h eq 453 5251 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^459) 0 := oneCut s h eq 459 4452 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^462) 0 := oneCut s h eq 462 4452 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^468) 0 := oneCut s h eq 468 1032 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^469) 0 := oneCut s h eq 469 1032 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^470) 0 := oneCut s h eq 470 1032 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^471) 0 := oneCut s h eq 471 1032 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^474) 0 := oneCut s h eq 474 4126 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^489) 0 := oneCut s h eq 489 5123 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^495) 0 := oneCut s h eq 495 5153 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^496) 0 := oneCut s h eq 496 5153 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^497) 0 := oneCut s h eq 497 5153 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^501) 0 := oneCut s h eq 501 5217 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^507) 0 := oneCut s h eq 507 5153 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^531) 0 := oneCut s h eq 531 5153 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^532) 0 := oneCut s h eq 532 5153 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^533) 0 := oneCut s h eq 533 5153 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^535) 0 := oneCut s h eq 535 5266 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^536) 0 := oneCut s h eq 536 5266 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^537) 0 := oneCut s h eq 537 5123 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^549) 0 := oneCut s h eq 549 5251 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^552) 0 := oneCut s h eq 552 5656 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^553) 0 := oneCut s h eq 553 5656 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^558) 0 := oneCut s h eq 558 5146 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^564) 0 := oneCut s h eq 564 1032 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^565) 0 := oneCut s h eq 565 1032 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^566) 0 := oneCut s h eq 566 1032 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^567) 0 := oneCut s h eq 567 1032 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^570) 0 := oneCut s h eq 570 4126 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^594) 0 := oneCut s h eq 594 1088 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^612) 0 := oneCut s h eq 612 5132 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^630) 0 := oneCut s h eq 630 1026 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^636) 0 := oneCut s h eq 636 9310 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^637) 0 := oneCut s h eq 637 9310 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^638) 0 := oneCut s h eq 638 9310 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^642) 0 := oneCut s h eq 642 4182 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^648) 0 := oneCut s h eq 648 5146 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^660) 0 := oneCut s h eq 660 4188 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^675) 0 := oneCut s h eq 675 96 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^678) 0 := oneCut s h eq 678 96 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^684) 0 := oneCut s h eq 684 96 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^685) 0 := oneCut s h eq 685 96 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^686) 0 := oneCut s h eq 686 96 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^687) 0 := oneCut s h eq 687 96 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^690) 0 := oneCut s h eq 690 96 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^696) 0 := oneCut s h eq 696 96 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^708) 0 := oneCut s h eq 708 96 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^720) 0 := oneCut s h eq 720 96 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^721) 0 := oneCut s h eq 721 96 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^722) 0 := oneCut s h eq 722 96 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^723) 0 := oneCut s h eq 723 96 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^726) 0 := oneCut s h eq 726 96 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^733) 0 := oneCut s h eq 733 96 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^807) 0 := oneCut s h eq 807 5388 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^809) 0 := oneCut s h eq 809 5388 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^810) 0 := oneCut s h eq 810 5148 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^811) 0 := oneCut s h eq 811 5148 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^812) 0 := oneCut s h eq 812 5148 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^835) 0 := oneCut s h eq 835 5142 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^846) 0 := oneCut s h eq 846 1040 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^847) 0 := oneCut s h eq 847 1040 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^848) 0 := oneCut s h eq 848 1040 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^849) 0 := oneCut s h eq 849 1040 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^850) 0 := oneCut s h eq 850 1040 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^851) 0 := oneCut s h eq 851 1040 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^853) 0 := oneCut s h eq 853 5132 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^856) 0 := oneCut s h eq 856 5148 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^859) 0 := oneCut s h eq 859 4126 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^862) 0 := oneCut s h eq 862 4126 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^873) 0 := oneCut s h eq 873 5153 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^874) 0 := oneCut s h eq 874 5153 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^875) 0 := oneCut s h eq 875 5153 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^880) 0 := oneCut s h eq 880 4452 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^883) 0 := oneCut s h eq 883 4452 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^886) 0 := oneCut s h eq 886 4452 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^891) 0 := oneCut s h eq 891 5153 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^892) 0 := oneCut s h eq 892 5153 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^893) 0 := oneCut s h eq 893 5153 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^901) 0 := oneCut s h eq 901 4452 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^904) 0 := oneCut s h eq 904 4452 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^907) 0 := oneCut s h eq 907 4452 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^910) 0 := oneCut s h eq 910 4452 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^916) 0 := oneCut s h eq 916 5153 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^919) 0 := oneCut s h eq 919 5488 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^922) 0 := oneCut s h eq 922 5488 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^937) 0 := oneCut s h eq 937 5656 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^940) 0 := oneCut s h eq 940 5936 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^943) 0 := oneCut s h eq 943 1040 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^946) 0 := oneCut s h eq 946 1040 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^969) 0 := oneCut s h eq 969 320 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^970) 0 := oneCut s h eq 970 320 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^971) 0 := oneCut s h eq 971 320 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^976) 0 := oneCut s h eq 976 320 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^979) 0 := oneCut s h eq 979 320 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^982) 0 := oneCut s h eq 982 320 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^987) 0 := oneCut s h eq 987 320 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^988) 0 := oneCut s h eq 988 320 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^989) 0 := oneCut s h eq 989 320 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^990) 0 := oneCut s h eq 990 320 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^991) 0 := oneCut s h eq 991 320 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^992) 0 := oneCut s h eq 992 320 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^993) 0 := oneCut s h eq 993 320 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^997) 0 := oneCut s h eq 997 320 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^1000) 0 := oneCut s h eq 1000 320 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^1003) 0 := oneCut s h eq 1003 4174 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^1012) 0 := oneCut s h eq 1012 320 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^1015) 0 := oneCut s h eq 1015 320 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^1018) 0 := oneCut s h eq 1018 320 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^1033) 0 := oneCut s h eq 1033 320 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^1036) 0 := oneCut s h eq 1036 320 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^1039) 0 := oneCut s h eq 1039 4186 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^1060) 0 := oneCut s h eq 1060 96 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^1063) 0 := oneCut s h eq 1063 96 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^1066) 0 := oneCut s h eq 1066 96 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^1081) 0 := oneCut s h eq 1081 96 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^1084) 0 := oneCut s h eq 1084 96 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^1087) 0 := oneCut s h eq 1087 96 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^1569) 0 := oneCut s h eq 1569 4452 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^1570) 0 := oneCut s h eq 1570 4452 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^1571) 0 := oneCut s h eq 1571 4452 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 5644 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 5644 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5148 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5148 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^1580) 0 := oneCut s h eq 1580 5148 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 4452 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 4452 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^1595) 0 := oneCut s h eq 1595 4452 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 5146 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 5146 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^1604) 0 := oneCut s h eq 1604 5146 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^1613) 0 := oneCut s h eq 1613 4452 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^1616) 0 := oneCut s h eq 1616 4452 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^1619) 0 := oneCut s h eq 1619 4452 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^1622) 0 := oneCut s h eq 1622 4636 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^1625) 0 := oneCut s h eq 1625 4636 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^1628) 0 := oneCut s h eq 1628 4126 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^1631) 0 := oneCut s h eq 1631 4126 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^1641) 0 := oneCut s h eq 1641 5153 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^1642) 0 := oneCut s h eq 1642 5153 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^1643) 0 := oneCut s h eq 1643 5153 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 5153 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 5153 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^1649) 0 := oneCut s h eq 1649 5153 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 5984 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^1653) 0 := oneCut s h eq 1653 5217 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^1654) 0 := oneCut s h eq 1654 5217 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^1655) 0 := oneCut s h eq 1655 5217 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^1661) 0 := oneCut s h eq 1661 5153 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^1670) 0 := oneCut s h eq 1670 5644 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^1673) 0 := oneCut s h eq 1673 5676 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^1676) 0 := oneCut s h eq 1676 9852 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^1685) 0 := oneCut s h eq 1685 5153 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^1688) 0 := oneCut s h eq 1688 5650 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^1691) 0 := oneCut s h eq 1691 5680 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^1694) 0 := oneCut s h eq 1694 5984 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^1697) 0 := oneCut s h eq 1697 5984 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^1700) 0 := oneCut s h eq 1700 5744 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^1703) 0 := oneCut s h eq 1703 5744 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^1743) 0 := oneCut s h eq 1743 5220 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^1744) 0 := oneCut s h eq 1744 5220 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^1745) 0 := oneCut s h eq 1745 5220 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^1746) 0 := oneCut s h eq 1746 1088 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^1747) 0 := oneCut s h eq 1747 1088 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^1748) 0 := oneCut s h eq 1748 1088 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 1088 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 1088 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^1751) 0 := oneCut s h eq 1751 1088 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^1760) 0 := oneCut s h eq 1760 5194 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^1766) 0 := oneCut s h eq 1766 5132 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^1769) 0 := oneCut s h eq 1769 5196 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^1772) 0 := oneCut s h eq 1772 4174 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^1784) 0 := oneCut s h eq 1784 5138 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^1787) 0 := oneCut s h eq 1787 5202 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^1790) 0 := oneCut s h eq 1790 5204 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^1793) 0 := oneCut s h eq 1793 5476 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^1796) 0 := oneCut s h eq 1796 4182 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^1799) 0 := oneCut s h eq 1799 4182 (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^1829) 0 := oneCut s h eq 1829 96 (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^1832) 0 := oneCut s h eq 1832 96 (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^1835) 0 := oneCut s h eq 1835 96 (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^1838) 0 := oneCut s h eq 1838 96 (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) (2^1841) 0 := oneCut s h eq 1841 96 (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^1844) 0 := oneCut s h eq 1844 96 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^1847) 0 := oneCut s h eq 1847 96 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^1989) 0 := oneCut s h eq 1989 5146 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 1088 (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^2081) 0 := oneCut s h eq 2081 5217 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^2084) 0 := oneCut s h eq 2084 5146 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^2349) 0 := oneCut s h eq 2349 768 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 768 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^2351) 0 := oneCut s h eq 2351 768 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 768 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 4634 (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^2422) 0 := oneCut s h eq 2422 4452 (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^2435) 0 := oneCut s h eq 2435 768 (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^2518) 0 := oneCut s h eq 2518 320 (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^843 ||| 2^1557) 0 := pairCut s h eq 843 1557 471340056 (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) (2^897 ||| 2^1557) 0 := pairCut s h eq 897 1557 201332064 (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^789 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {789,1557,1558} {3,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c215 : Cut (present s) (2^789 ||| 2^1582) 0 := pairCut s h eq 1582 789 201332248 (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^789 ||| 2^1606) 0 := pairCut s h eq 1606 789 201332248 (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^789 ||| 2^1651) 0 := pairCut s h eq 1651 789 425989728 (by decide +kernel)
include s h eq in
private theorem c218 : Cut (present s) (2^789 ||| 2^791) 0 := pairCut s h eq 791 789 17039620 (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) (2^789 ||| 2^803 ||| 2^1557) 0 := manyCut s h eq {789,803,1557} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^789 ||| 2^815) 0 := pairCut s h eq 815 789 17039620 (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^789 ||| 2^790) 0 := pairCut s h eq 790 789 17039620 (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^789 ||| 2^808) 0 := pairCut s h eq 808 789 17039620 (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) (2^789 ||| 2^814) 0 := pairCut s h eq 814 789 17039620 (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) (2^789 ||| 2^827 ||| 2^1557 ||| 2^1600) 0 := manyCut s h eq {789,827,1557,1600} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) (2^789 ||| 2^845) 0 := pairCut s h eq 845 789 83891224 (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^899 ||| 2^1557) 0 := pairCut s h eq 899 1557 471930208 (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^789 ||| 2^832) 0 := pairCut s h eq 832 789 17039620 (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^789 ||| 2^838) 0 := pairCut s h eq 838 789 17039620 (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^844 ||| 2^1600) 0 := pairCut s h eq 844 1600 68164632 (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) (2^802 ||| 2^896) 0 := pairCut s h eq 802 896 151005300 (by decide +kernel)
include s h eq in
private theorem c231 : Cut (present s) (2^789 ||| 2^826 ||| 2^896) 0 := manyCut s h eq {789,826,896} {1} {1} 0 (by decide +kernel)
include s h eq in
private theorem c232 : Cut (present s) (2^895 ||| 2^896) 0 := pairCut s h eq 895 896 18874656 (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^896 ||| 2^898) 0 := pairCut s h eq 898 896 18874656 (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) (2^547 ||| 2^801) 0 := pairCut s h eq 547 801 276041844 (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^801 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {801,1557,1558} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) (2^791 ||| 2^801 ||| 2^1557) 0 := manyCut s h eq {791,801,1557} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^801 ||| 2^803) 0 := pairCut s h eq 803 801 274993252 (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^801 ||| 2^815) 0 := pairCut s h eq 815 801 83893268 (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) (2^801 ||| 2^827) 0 := pairCut s h eq 827 801 274993252 (by decide +kernel)
include s h eq in
private theorem c240 : Cut (present s) (2^801 ||| 2^845) 0 := pairCut s h eq 845 801 274993252 (by decide +kernel)
include s h eq in
private theorem c241 : Cut (present s) (2^801 ||| 2^896) 0 := pairCut s h eq 896 801 83895412 (by decide +kernel)
include s h eq in
private theorem c242 : Cut (present s) (2^801 ||| 2^899) 0 := pairCut s h eq 899 801 83897460 (by decide +kernel)
include s h eq in
private theorem c243 : Cut (present s) (2^813 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {813,1557,1558} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c244 : Cut (present s) (2^813 ||| 2^1582) 0 := pairCut s h eq 1582 813 269422607 (by decide +kernel)
include s h eq in
private theorem c245 : Cut (present s) (2^813 ||| 2^1651) 0 := pairCut s h eq 1651 813 134485600 (by decide +kernel)
include s h eq in
private theorem c246 : Cut (present s) (2^791 ||| 2^813) 0 := pairCut s h eq 791 813 17039620 (by decide +kernel)
include s h eq in
private theorem c247 : Cut (present s) (2^803 ||| 2^813) 0 := pairCut s h eq 803 813 151002132 (by decide +kernel)
include s h eq in
private theorem c248 : Cut (present s) (2^813 ||| 2^815) 0 := pairCut s h eq 815 813 269422607 (by decide +kernel)
include s h eq in
private theorem c249 : Cut (present s) (2^790 ||| 2^813) 0 := pairCut s h eq 790 813 17039620 (by decide +kernel)
include s h eq in
private theorem c250 : Cut (present s) (2^802 ||| 2^813) 0 := pairCut s h eq 802 813 151002132 (by decide +kernel)
include s h eq in
private theorem c251 : Cut (present s) (2^808 ||| 2^813) 0 := pairCut s h eq 808 813 17039620 (by decide +kernel)
include s h eq in
private theorem c252 : Cut (present s) (2^813 ||| 2^814) 0 := pairCut s h eq 814 813 269422607 (by decide +kernel)
include s h eq in
private theorem c253 : Cut (present s) (2^813 ||| 2^832) 0 := pairCut s h eq 832 813 17039620 (by decide +kernel)
include s h eq in
private theorem c254 : Cut (present s) (2^813 ||| 2^838) 0 := pairCut s h eq 838 813 17039620 (by decide +kernel)
include s h eq in
private theorem c255 : Cut (present s) (2^1600 ||| 2^1781) 0 := pairCut s h eq 1781 1600 34603536 (by decide +kernel)
include s h eq in
private theorem c256 : Cut (present s) (2^547 ||| 2^826) 0 := pairCut s h eq 547 826 67247122 (by decide +kernel)
include s h eq in
private theorem c257 : Cut (present s) (2^826 ||| 2^827) 0 := pairCut s h eq 827 826 274993252 (by decide +kernel)
include s h eq in
private theorem c258 : Cut (present s) (2^826 ||| 2^845) 0 := pairCut s h eq 845 826 274993252 (by decide +kernel)
include s h eq in
private theorem c259 : Cut (present s) (2^802 ||| 2^827) 0 := pairCut s h eq 802 827 274993252 (by decide +kernel)
include s h eq in
private theorem c260 : Cut (present s) (2^808 ||| 2^827) 0 := pairCut s h eq 808 827 151000076 (by decide +kernel)
include s h eq in
private theorem c261 : Cut (present s) (2^827 ||| 2^838) 0 := pairCut s h eq 838 827 68162838 (by decide +kernel)
include s h eq in
private theorem c262 : Cut (present s) (2^827 ||| 2^844) 0 := pairCut s h eq 844 827 274993252 (by decide +kernel)
include s h eq in
private theorem c263 : Cut (present s) (2^813 ||| 2^827 ||| 2^895) 0 := manyCut s h eq {813,827,895} {1} {1} 0 (by decide +kernel)
include s h eq in
private theorem c264 : Cut (present s) (2^813 ||| 2^827 ||| 2^898) 0 := manyCut s h eq {813,827,898} {1} {1} 0 (by decide +kernel)
include s h eq in
private theorem c265 : Cut (present s) (2^547 ||| 2^845) 0 := pairCut s h eq 547 845 337253570 (by decide +kernel)
include s h eq in
private theorem c266 : Cut (present s) (2^790 ||| 2^845) 0 := pairCut s h eq 790 845 151001112 (by decide +kernel)
include s h eq in
private theorem c267 : Cut (present s) (2^802 ||| 2^845) 0 := pairCut s h eq 802 845 274993252 (by decide +kernel)
include s h eq in
private theorem c268 : Cut (present s) (2^832 ||| 2^845) 0 := pairCut s h eq 832 845 83893524 (by decide +kernel)
include s h eq in
private theorem c269 : Cut (present s) (2^838 ||| 2^845) 0 := pairCut s h eq 838 845 68164884 (by decide +kernel)
include s h eq in
private theorem c270 : Cut (present s) (2^844 ||| 2^845) 0 := pairCut s h eq 844 845 1572888 (by decide +kernel)
include s h eq in
private theorem c271 : Cut (present s) (2^813 ||| 2^845 ||| 2^895) 0 := manyCut s h eq {813,845,895} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c272 : Cut (present s) (2^813 ||| 2^845 ||| 2^898) 0 := manyCut s h eq {813,845,898} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c273 : Cut (present s) (2^813 ||| 2^826 ||| 2^896) 0 := manyCut s h eq {813,826,896} {1} {1} 0 (by decide +kernel)
include s h eq in
private theorem c274 : Cut (present s) (2^517 ||| 2^1606) 0 := pairCut s h eq 517 1606 470555154 (by decide +kernel)
include s h eq in
private theorem c275 : Cut (present s) (2^547 ||| 2^1606) 0 := pairCut s h eq 547 1606 67247122 (by decide +kernel)
include s h eq in
private theorem c276 : Cut (present s) (2^791 ||| 2^1606) 0 := pairCut s h eq 791 1606 201333272 (by decide +kernel)
include s h eq in
private theorem c277 : Cut (present s) (2^827 ||| 2^1606) 0 := pairCut s h eq 827 1606 68164626 (by decide +kernel)
include s h eq in
private theorem c278 : Cut (present s) (2^896 ||| 2^1606) 0 := pairCut s h eq 896 1606 404362592 (by decide +kernel)
include s h eq in
private theorem c279 : Cut (present s) (2^899 ||| 2^1606) 0 := pairCut s h eq 899 1606 404362592 (by decide +kernel)
include s h eq in
private theorem c280 : Cut (present s) (2^1583 ||| 2^1606) 0 := pairCut s h eq 1583 1606 303960606 (by decide +kernel)
include s h eq in
private theorem c281 : Cut (present s) (2^1601 ||| 2^1606) 0 := pairCut s h eq 1601 1606 34603536 (by decide +kernel)
include s h eq in
private theorem c282 : Cut (present s) (2^1606 ||| 2^1607) 0 := pairCut s h eq 1607 1606 34603536 (by decide +kernel)
include s h eq in
private theorem c283 : Cut (present s) (2^1606 ||| 2^1652) 0 := pairCut s h eq 1652 1606 167777632 (by decide +kernel)
include s h eq in
private theorem c284 : Cut (present s) (2^1606 ||| 2^1664) 0 := pairCut s h eq 1664 1606 100669978 (by decide +kernel)
include s h eq in
private theorem c285 : Cut (present s) (2^1606 ||| 2^1667) 0 := pairCut s h eq 1667 1606 100669978 (by decide +kernel)
include s h eq in
private theorem c286 : Cut (present s) (2^1606 ||| 2^1679) 0 := pairCut s h eq 1679 1606 303960606 (by decide +kernel)
include s h eq in
private theorem c287 : Cut (present s) (2^825 ||| 2^1582) 0 := pairCut s h eq 1582 825 470947340 (by decide +kernel)
include s h eq in
private theorem c288 : Cut (present s) (2^825 ||| 2^1606) 0 := pairCut s h eq 1606 825 68164626 (by decide +kernel)
include s h eq in
private theorem c289 : Cut (present s) (2^803 ||| 2^825) 0 := pairCut s h eq 803 825 274993252 (by decide +kernel)
include s h eq in
private theorem c290 : Cut (present s) (2^825 ||| 2^827) 0 := pairCut s h eq 827 825 274993252 (by decide +kernel)
include s h eq in
private theorem c291 : Cut (present s) (2^825 ||| 2^845) 0 := pairCut s h eq 845 825 274993252 (by decide +kernel)
include s h eq in
private theorem c292 : Cut (present s) (2^802 ||| 2^825) 0 := pairCut s h eq 802 825 274993252 (by decide +kernel)
include s h eq in
private theorem c293 : Cut (present s) (2^808 ||| 2^825) 0 := pairCut s h eq 808 825 151000076 (by decide +kernel)
include s h eq in
private theorem c294 : Cut (present s) (2^825 ||| 2^826) 0 := pairCut s h eq 826 825 274993252 (by decide +kernel)
include s h eq in
private theorem c295 : Cut (present s) (2^791 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {791,1557,1558} {3,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c296 : Cut (present s) (2^815 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {815,1557,1558} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c297 : Cut (present s) (2^899 ||| 2^1558) 0 := pairCut s h eq 899 1558 471930208 (by decide +kernel)
include s h eq in
private theorem c298 : Cut (present s) (2^790 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {790,1557,1558} {3,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c299 : Cut (present s) (2^814 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {814,1557,1558} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c300 : Cut (present s) (2^825 ||| 2^832 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {825,832,1557,1558} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c301 : Cut (present s) (2^825 ||| 2^838) 0 := pairCut s h eq 838 825 68162838 (by decide +kernel)
include s h eq in
private theorem c302 : Cut (present s) (2^844 ||| 2^1558) 0 := pairCut s h eq 844 1558 471340056 (by decide +kernel)
include s h eq in
private theorem c303 : Cut (present s) (2^1558 ||| 2^1652) 0 := pairCut s h eq 1652 1558 201332064 (by decide +kernel)
include s h eq in
private theorem c304 : Cut (present s) (2^790 ||| 2^825 ||| 2^896) 0 := manyCut s h eq {790,825,896} {1} {1} 0 (by decide +kernel)
include s h eq in
private theorem c305 : Cut (present s) (2^814 ||| 2^825 ||| 2^896) 0 := manyCut s h eq {814,825,896} {1} {1} 0 (by decide +kernel)
include s h eq in
private theorem c306 : Cut (present s) (2^791 ||| 2^825 ||| 2^1557 ||| 2^1600) 0 := manyCut s h eq {791,825,1557,1600} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c307 : Cut (present s) (2^825 ||| 2^832 ||| 2^1557 ||| 2^1600) 0 := manyCut s h eq {825,832,1557,1600} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c308 : Cut (present s) (2^790 ||| 2^815) 0 := pairCut s h eq 790 815 17039620 (by decide +kernel)
include s h eq in
private theorem c309 : Cut (present s) (2^802 ||| 2^815) 0 := pairCut s h eq 802 815 151002132 (by decide +kernel)
include s h eq in
private theorem c310 : Cut (present s) (2^808 ||| 2^815) 0 := pairCut s h eq 808 815 17039620 (by decide +kernel)
include s h eq in
private theorem c311 : Cut (present s) (2^814 ||| 2^815) 0 := pairCut s h eq 814 815 269422607 (by decide +kernel)
include s h eq in
private theorem c312 : Cut (present s) (2^815 ||| 2^832) 0 := pairCut s h eq 832 815 17039620 (by decide +kernel)
include s h eq in
private theorem c313 : Cut (present s) (2^815 ||| 2^838) 0 := pairCut s h eq 838 815 17039620 (by decide +kernel)
include s h eq in
private theorem c314 : Cut (present s) (2^815 ||| 2^825 ||| 2^895) 0 := manyCut s h eq {815,825,895} {1} {1} 0 (by decide +kernel)
include s h eq in
private theorem c315 : Cut (present s) (2^815 ||| 2^825 ||| 2^898) 0 := manyCut s h eq {815,825,898} {1} {1} 0 (by decide +kernel)
include s h eq in
private theorem c316 : Cut (present s) (2^499 ||| 2^1651) 0 := pairCut s h eq 499 1651 342236224 (by decide +kernel)
include s h eq in
private theorem c317 : Cut (present s) (2^547 ||| 2^1651) 0 := pairCut s h eq 547 1651 67247170 (by decide +kernel)
include s h eq in
private theorem c318 : Cut (present s) (2^791 ||| 2^1651) 0 := pairCut s h eq 791 1651 358881888 (by decide +kernel)
include s h eq in
private theorem c319 : Cut (present s) (2^815 ||| 2^1651) 0 := pairCut s h eq 815 1651 67377760 (by decide +kernel)
include s h eq in
private theorem c320 : Cut (present s) (2^790 ||| 2^1651) 0 := pairCut s h eq 790 1651 201333344 (by decide +kernel)
include s h eq in
private theorem c321 : Cut (present s) (2^808 ||| 2^1651) 0 := pairCut s h eq 808 1651 67377760 (by decide +kernel)
include s h eq in
private theorem c322 : Cut (present s) (2^814 ||| 2^1651) 0 := pairCut s h eq 814 1651 67377760 (by decide +kernel)
include s h eq in
private theorem c323 : Cut (present s) (2^825 ||| 2^844) 0 := pairCut s h eq 844 825 274993252 (by decide +kernel)
include s h eq in
private theorem c324 : Cut (present s) (2^448 ||| 2^825 ||| 2^832 ||| 2^1557) 0 := manyCut s h eq {448,825,832,1557} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c325 : Cut (present s) (2^547 ||| 2^832) 0 := pairCut s h eq 547 832 406066250 (by decide +kernel)
include s h eq in
private theorem c326 : Cut (present s) (2^449 ||| 2^825 ||| 2^832 ||| 2^1557) 0 := manyCut s h eq {449,825,832,1557} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c327 : Cut (present s) (2^522 ||| 2^825) 0 := pairCut s h eq 522 825 470946892 (by decide +kernel)
include s h eq in
private theorem c328 : Cut (present s) (2^500 ||| 2^517 ||| 2^1651) 0 := manyCut s h eq {500,517,1651} {2,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c329 : Cut (present s) (2^517 ||| 2^518) 0 := pairCut s h eq 518 517 67638412 (by decide +kernel)
include s h eq in
private theorem c330 : Cut (present s) (2^517 ||| 2^542) 0 := pairCut s h eq 542 517 142617611 (by decide +kernel)
include s h eq in
private theorem c331 : Cut (present s) (2^517 ||| 2^545 ||| 2^1651) 0 := manyCut s h eq {517,545,1651} {2,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c332 : Cut (present s) (2^517 ||| 2^548) 0 := pairCut s h eq 548 517 75502674 (by decide +kernel)
include s h eq in
private theorem c333 : Cut (present s) (2^517 ||| 2^554) 0 := pairCut s h eq 554 517 67640456 (by decide +kernel)
include s h eq in
private theorem c334 : Cut (present s) (2^500 ||| 2^541) 0 := pairCut s h eq 500 541 75506763 (by decide +kernel)
include s h eq in
private theorem c335 : Cut (present s) (2^518 ||| 2^541) 0 := pairCut s h eq 518 541 75508747 (by decide +kernel)
include s h eq in
private theorem c336 : Cut (present s) (2^541 ||| 2^542) 0 := pairCut s h eq 542 541 276041844 (by decide +kernel)
include s h eq in
private theorem c337 : Cut (present s) (2^541 ||| 2^545) 0 := pairCut s h eq 545 541 276041844 (by decide +kernel)
include s h eq in
private theorem c338 : Cut (present s) (2^541 ||| 2^548) 0 := pairCut s h eq 548 541 276041844 (by decide +kernel)
include s h eq in
private theorem c339 : Cut (present s) (2^541 ||| 2^554) 0 := pairCut s h eq 554 541 75508747 (by decide +kernel)
include s h eq in
private theorem c340 : Cut (present s) (2^500 ||| 2^544 ||| 2^1651) 0 := manyCut s h eq {500,544,1651} {2,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c341 : Cut (present s) (2^518 ||| 2^544 ||| 2^1651) 0 := manyCut s h eq {518,544,1651} {2,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c342 : Cut (present s) (2^542 ||| 2^544) 0 := pairCut s h eq 542 544 276041844 (by decide +kernel)
include s h eq in
private theorem c343 : Cut (present s) (2^544 ||| 2^545) 0 := pairCut s h eq 545 544 271913013 (by decide +kernel)
include s h eq in
private theorem c344 : Cut (present s) (2^544 ||| 2^548) 0 := pairCut s h eq 548 544 276041844 (by decide +kernel)
include s h eq in
private theorem c345 : Cut (present s) (2^423 ||| 2^544) 0 := pairCut s h eq 423 544 336403465 (by decide +kernel)
include s h eq in
private theorem c346 : Cut (present s) (2^447 ||| 2^544) 0 := pairCut s h eq 447 544 134290433 (by decide +kernel)
include s h eq in
private theorem c347 : Cut (present s) (2^498 ||| 2^554) 0 := pairCut s h eq 498 554 142612504 (by decide +kernel)
include s h eq in
private theorem c348 : Cut (present s) (2^510 ||| 2^554) 0 := pairCut s h eq 510 554 75504778 (by decide +kernel)
include s h eq in
private theorem c349 : Cut (present s) (2^516 ||| 2^544 ||| 2^554) 0 := manyCut s h eq {516,544,554} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c350 : Cut (present s) (2^519 ||| 2^554) 0 := pairCut s h eq 519 554 67640329 (by decide +kernel)
include s h eq in
private theorem c351 : Cut (present s) (2^522 ||| 2^554) 0 := pairCut s h eq 522 554 67640458 (by decide +kernel)
include s h eq in
private theorem c352 : Cut (present s) (2^534 ||| 2^554) 0 := pairCut s h eq 534 554 337253379 (by decide +kernel)
include s h eq in
private theorem c353 : Cut (present s) (2^540 ||| 2^554) 0 := pairCut s h eq 540 554 142617611 (by decide +kernel)
include s h eq in
private theorem c354 : Cut (present s) (2^543 ||| 2^544) 0 := pairCut s h eq 543 544 271913013 (by decide +kernel)
include s h eq in
private theorem c355 : Cut (present s) (2^546 ||| 2^554) 0 := pairCut s h eq 546 554 337253698 (by decide +kernel)
include s h eq in
private theorem c356 : Cut (present s) (2^554 ||| 2^555) 0 := pairCut s h eq 555 554 1572888 (by decide +kernel)
include s h eq in
private theorem c357 : Cut (present s) (2^554 ||| 2^591) 0 := pairCut s h eq 591 554 75502661 (by decide +kernel)
include s h eq in
private theorem c358 : Cut (present s) (2^554 ||| 2^627) 0 := pairCut s h eq 627 554 75502595 (by decide +kernel)
include s h eq in
private theorem c359 : Cut (present s) (2^554 ||| 2^639) 0 := pairCut s h eq 639 554 75502916 (by decide +kernel)
include s h eq in
private theorem c360 : Cut (present s) (2^448 ||| 2^1781) 0 := pairCut s h eq 448 1781 478223200 (by decide +kernel)
include s h eq in
private theorem c361 : Cut (present s) (2^449 ||| 2^1781) 0 := pairCut s h eq 449 1781 201333600 (by decide +kernel)
include s h eq in
private theorem c362 : Cut (present s) (2^522 ||| 2^1781) 0 := pairCut s h eq 522 1781 71308302 (by decide +kernel)
include s h eq in
private theorem c363 : Cut (present s) (2^534 ||| 2^825) 0 := pairCut s h eq 534 825 67247122 (by decide +kernel)
include s h eq in
private theorem c364 : Cut (present s) (2^894 ||| 2^1582) 0 := pairCut s h eq 1582 894 67639648 (by decide +kernel)
include s h eq in
private theorem c365 : Cut (present s) (2^894 ||| 2^1600) 0 := pairCut s h eq 1600 894 437524832 (by decide +kernel)
include s h eq in
private theorem c366 : Cut (present s) (2^894 ||| 2^1606) 0 := pairCut s h eq 1606 894 337254752 (by decide +kernel)
include s h eq in
private theorem c367 : Cut (present s) (2^803 ||| 2^894) 0 := pairCut s h eq 803 894 151005300 (by decide +kernel)
include s h eq in
private theorem c368 : Cut (present s) (2^802 ||| 2^894) 0 := pairCut s h eq 802 894 151005300 (by decide +kernel)
include s h eq in
private theorem c369 : Cut (present s) (2^894 ||| 2^896) 0 := pairCut s h eq 896 894 18874656 (by decide +kernel)
include s h eq in
private theorem c370 : Cut (present s) (2^808 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {808,1557,1558} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c371 : Cut (present s) (2^790 ||| 2^827 ||| 2^894) 0 := manyCut s h eq {790,827,894} {1} {1} 0 (by decide +kernel)
include s h eq in
private theorem c372 : Cut (present s) (2^814 ||| 2^827 ||| 2^894) 0 := manyCut s h eq {814,827,894} {1} {1} 0 (by decide +kernel)
include s h eq in
private theorem c373 : Cut (present s) (2^827 ||| 2^832 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {827,832,1557,1558} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c374 : Cut (present s) (2^894 ||| 2^895) 0 := pairCut s h eq 895 894 18874656 (by decide +kernel)
include s h eq in
private theorem c375 : Cut (present s) (2^894 ||| 2^898) 0 := pairCut s h eq 898 894 18874656 (by decide +kernel)
include s h eq in
private theorem c376 : Cut (present s) (2^808 ||| 2^845 ||| 2^894) 0 := manyCut s h eq {808,845,894} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c377 : Cut (present s) (2^814 ||| 2^845 ||| 2^894) 0 := manyCut s h eq {814,845,894} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c378 : Cut (present s) (2^894 ||| 2^899) 0 := pairCut s h eq 899 894 18874656 (by decide +kernel)
include s h eq in
private theorem c379 : Cut (present s) (2^448 ||| 2^827 ||| 2^832 ||| 2^1557) 0 := manyCut s h eq {448,827,832,1557} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c380 : Cut (present s) (2^449 ||| 2^827 ||| 2^832 ||| 2^1557) 0 := manyCut s h eq {449,827,832,1557} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c381 : Cut (present s) (2^534 ||| 2^827) 0 := pairCut s h eq 534 827 67247122 (by decide +kernel)
include s h eq in
private theorem c382 : Cut (present s) (2^448 ||| 2^1738) 0 := pairCut s h eq 448 1738 142612578 (by decide +kernel)
include s h eq in
private theorem c383 : Cut (present s) (2^499 ||| 2^1738) 0 := pairCut s h eq 499 1738 71310530 (by decide +kernel)
include s h eq in
private theorem c384 : Cut (present s) (2^517 ||| 2^1738) 0 := pairCut s h eq 517 1738 142611468 (by decide +kernel)
include s h eq in
private theorem c385 : Cut (present s) (2^541 ||| 2^1738) 0 := pairCut s h eq 541 1738 339941443 (by decide +kernel)
include s h eq in
private theorem c386 : Cut (present s) (2^544 ||| 2^1738) 0 := pairCut s h eq 544 1738 67181122 (by decide +kernel)
include s h eq in
private theorem c387 : Cut (present s) (2^547 ||| 2^1738) 0 := pairCut s h eq 547 1738 67247298 (by decide +kernel)
include s h eq in
private theorem c388 : Cut (present s) (2^1581 ||| 2^1582) 0 := pairCut s h eq 1582 1581 269422607 (by decide +kernel)
include s h eq in
private theorem c389 : Cut (present s) (2^1581 ||| 2^1600) 0 := pairCut s h eq 1600 1581 100669980 (by decide +kernel)
include s h eq in
private theorem c390 : Cut (present s) (2^1581 ||| 2^1606) 0 := pairCut s h eq 1606 1581 303960606 (by decide +kernel)
include s h eq in
private theorem c391 : Cut (present s) (2^500 ||| 2^1581) 0 := pairCut s h eq 500 1581 470686232 (by decide +kernel)
include s h eq in
private theorem c392 : Cut (present s) (2^789 ||| 2^1581) 0 := pairCut s h eq 789 1581 201333272 (by decide +kernel)
include s h eq in
private theorem c393 : Cut (present s) (2^813 ||| 2^1581) 0 := pairCut s h eq 813 1581 269422607 (by decide +kernel)
include s h eq in
private theorem c394 : Cut (present s) (2^825 ||| 2^1581) 0 := pairCut s h eq 825 1581 201333260 (by decide +kernel)
include s h eq in
private theorem c395 : Cut (present s) (2^843 ||| 2^1581) 0 := pairCut s h eq 843 1581 337386520 (by decide +kernel)
include s h eq in
private theorem c396 : Cut (present s) (2^894 ||| 2^1581) 0 := pairCut s h eq 894 1581 134747488 (by decide +kernel)
include s h eq in
private theorem c397 : Cut (present s) (2^897 ||| 2^1581) 0 := pairCut s h eq 897 1581 134747488 (by decide +kernel)
include s h eq in
private theorem c398 : Cut (present s) (2^791 ||| 2^1581) 0 := pairCut s h eq 791 1581 201333272 (by decide +kernel)
include s h eq in
private theorem c399 : Cut (present s) (2^801 ||| 2^1558 ||| 2^1581) 0 := manyCut s h eq {801,1558,1581} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c400 : Cut (present s) (2^547 ||| 2^1599) 0 := pairCut s h eq 547 1599 504632394 (by decide +kernel)
include s h eq in
private theorem c401 : Cut (present s) (2^1582 ||| 2^1599) 0 := pairCut s h eq 1582 1599 337384988 (by decide +kernel)
include s h eq in
private theorem c402 : Cut (present s) (2^1599 ||| 2^1600) 0 := pairCut s h eq 1600 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c403 : Cut (present s) (2^1599 ||| 2^1606) 0 := pairCut s h eq 1606 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c404 : Cut (present s) (2^789 ||| 2^1599) 0 := pairCut s h eq 789 1599 201333272 (by decide +kernel)
include s h eq in
private theorem c405 : Cut (present s) (2^791 ||| 2^1599) 0 := pairCut s h eq 791 1599 486808088 (by decide +kernel)
include s h eq in
private theorem c406 : Cut (present s) (2^843 ||| 2^1599) 0 := pairCut s h eq 843 1599 68164632 (by decide +kernel)
include s h eq in
private theorem c407 : Cut (present s) (2^894 ||| 2^1599) 0 := pairCut s h eq 894 1599 370414944 (by decide +kernel)
include s h eq in
private theorem c408 : Cut (present s) (2^897 ||| 2^1558) 0 := pairCut s h eq 897 1558 471930208 (by decide +kernel)
include s h eq in
private theorem c409 : Cut (present s) (2^1599 ||| 2^1781) 0 := pairCut s h eq 1781 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c410 : Cut (present s) (2^448 ||| 2^896 ||| 2^1599) 0 := manyCut s h eq {448,896,1599} {1,5,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c411 : Cut (present s) (2^449 ||| 2^896 ||| 2^1599) 0 := manyCut s h eq {449,896,1599} {1,5,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c412 : Cut (present s) (2^825 ||| 2^832 ||| 2^1558 ||| 2^1599) 0 := manyCut s h eq {825,832,1558,1599} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c413 : Cut (present s) (2^897 ||| 2^1599) 0 := pairCut s h eq 897 1599 471930208 (by decide +kernel)
include s h eq in
private theorem c414 : Cut (present s) (2^541 ||| 2^832 ||| 2^1599) 0 := manyCut s h eq {541,832,1599} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c415 : Cut (present s) (2^544 ||| 2^832 ||| 2^1599) 0 := manyCut s h eq {544,832,1599} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c416 : Cut (present s) (2^448 ||| 2^899) 0 := pairCut s h eq 448 899 336271712 (by decide +kernel)
include s h eq in
private theorem c417 : Cut (present s) (2^449 ||| 2^899) 0 := pairCut s h eq 449 899 336271712 (by decide +kernel)
include s h eq in
private theorem c418 : Cut (present s) (2^545 ||| 2^899) 0 := pairCut s h eq 545 899 67181601 (by decide +kernel)
include s h eq in
private theorem c419 : Cut (present s) (2^1582 ||| 2^1605) 0 := pairCut s h eq 1582 1605 303960606 (by decide +kernel)
include s h eq in
private theorem c420 : Cut (present s) (2^1600 ||| 2^1605) 0 := pairCut s h eq 1600 1605 34603536 (by decide +kernel)
include s h eq in
private theorem c421 : Cut (present s) (2^1605 ||| 2^1606) 0 := pairCut s h eq 1606 1605 34603536 (by decide +kernel)
include s h eq in
private theorem c422 : Cut (present s) (2^789 ||| 2^1605) 0 := pairCut s h eq 789 1605 201333272 (by decide +kernel)
include s h eq in
private theorem c423 : Cut (present s) (2^825 ||| 2^1605) 0 := pairCut s h eq 825 1605 68164626 (by decide +kernel)
include s h eq in
private theorem c424 : Cut (present s) (2^843 ||| 2^1605) 0 := pairCut s h eq 843 1605 68164632 (by decide +kernel)
include s h eq in
private theorem c425 : Cut (present s) (2^894 ||| 2^1605) 0 := pairCut s h eq 894 1605 370414944 (by decide +kernel)
include s h eq in
private theorem c426 : Cut (present s) (2^897 ||| 2^1605) 0 := pairCut s h eq 897 1605 404362592 (by decide +kernel)
include s h eq in
private theorem c427 : Cut (present s) (2^791 ||| 2^1605) 0 := pairCut s h eq 791 1605 201333272 (by decide +kernel)
include s h eq in
private theorem c428 : Cut (present s) (2^790 ||| 2^1605) 0 := pairCut s h eq 790 1605 201333272 (by decide +kernel)
include s h eq in
private theorem c429 : Cut (present s) (2^808 ||| 2^1605) 0 := pairCut s h eq 808 1605 67377682 (by decide +kernel)
include s h eq in
private theorem c430 : Cut (present s) (2^827 ||| 2^1605) 0 := pairCut s h eq 827 1605 68164626 (by decide +kernel)
include s h eq in
private theorem c431 : Cut (present s) (2^826 ||| 2^1605) 0 := pairCut s h eq 826 1605 68164626 (by decide +kernel)
include s h eq in
private theorem c432 : Cut (present s) (2^896 ||| 2^1605) 0 := pairCut s h eq 896 1605 404362592 (by decide +kernel)
include s h eq in
private theorem c433 : Cut (present s) (2^1582 ||| 2^1737) 0 := pairCut s h eq 1582 1737 100668444 (by decide +kernel)
include s h eq in
private theorem c434 : Cut (present s) (2^1600 ||| 2^1737) 0 := pairCut s h eq 1600 1737 100669538 (by decide +kernel)
include s h eq in
private theorem c435 : Cut (present s) (2^1651 ||| 2^1737) 0 := pairCut s h eq 1651 1737 71309922 (by decide +kernel)
include s h eq in
private theorem c436 : Cut (present s) (2^801 ||| 2^1737) 0 := pairCut s h eq 801 1737 407050848 (by decide +kernel)
include s h eq in
private theorem c437 : Cut (present s) (2^791 ||| 2^1737) 0 := pairCut s h eq 791 1737 407050848 (by decide +kernel)
include s h eq in
private theorem c438 : Cut (present s) (2^803 ||| 2^1737) 0 := pairCut s h eq 803 1737 407050848 (by decide +kernel)
include s h eq in
private theorem c439 : Cut (present s) (2^815 ||| 2^1737) 0 := pairCut s h eq 815 1737 407049244 (by decide +kernel)
include s h eq in
private theorem c440 : Cut (present s) (2^827 ||| 2^1737) 0 := pairCut s h eq 827 1737 407050848 (by decide +kernel)
include s h eq in
private theorem c441 : Cut (present s) (2^814 ||| 2^1737) 0 := pairCut s h eq 814 1737 407049244 (by decide +kernel)
include s h eq in
private theorem c442 : Cut (present s) (2^1577 ||| 2^1737) 0 := pairCut s h eq 1577 1737 167777292 (by decide +kernel)
include s h eq in
private theorem c443 : Cut (present s) (2^1583 ||| 2^1737) 0 := pairCut s h eq 1583 1737 407049244 (by decide +kernel)
include s h eq in
private theorem c444 : Cut (present s) (2^1601 ||| 2^1737) 0 := pairCut s h eq 1601 1737 167778402 (by decide +kernel)
include s h eq in
private theorem c445 : Cut (present s) (2^1558 ||| 2^1559 ||| 2^1737) 0 := manyCut s h eq {1558,1559,1737} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c446 : Cut (present s) (2^1558 ||| 2^1607 ||| 2^1737) 0 := manyCut s h eq {1558,1607,1737} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c447 : Cut (present s) (2^1664 ||| 2^1737) 0 := pairCut s h eq 1664 1737 100670050 (by decide +kernel)
include s h eq in
private theorem c448 : Cut (present s) (2^1667 ||| 2^1737) 0 := pairCut s h eq 1667 1737 341908066 (by decide +kernel)
include s h eq in
private theorem c449 : Cut (present s) (2^1679 ||| 2^1737) 0 := pairCut s h eq 1679 1737 71309922 (by decide +kernel)
include s h eq in
private theorem c450 : Cut (present s) (2^1737 ||| 2^1739) 0 := pairCut s h eq 1739 1737 270274588 (by decide +kernel)
include s h eq in
private theorem c451 : Cut (present s) (2^1737 ||| 2^1757) 0 := pairCut s h eq 1757 1737 37749312 (by decide +kernel)
include s h eq in
private theorem c452 : Cut (present s) (2^1737 ||| 2^1781) 0 := pairCut s h eq 1781 1737 37749312 (by decide +kernel)
include s h eq in
private theorem c453 : Cut (present s) (2^1559 ||| 2^1606 ||| 2^1737) 0 := manyCut s h eq {1559,1606,1737} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c454 : Cut (present s) (2^1606 ||| 2^1781) 0 := pairCut s h eq 1781 1606 34603536 (by decide +kernel)
include s h eq in
private theorem c455 : Cut (present s) (2^1738) (2^547 ||| 2^448) := propagate (add 451 (c13 s h eq) (add 553 (c37 s h eq) (add 685 (c56 s h eq) (add 721 (c63 s h eq) (add 496 (c25 s h eq) (add 565 (c40 s h eq) (add 733 (c67 s h eq) (add 532 (c30 s h eq) (add 469 (c19 s h eq) (add 535 (c32 s h eq) (add 637 (c48 s h eq) (add 499 (c383 s h eq) (add 517 (c384 s h eq) (add 541 (c385 s h eq) (add 544 (c386 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c456 : Cut (present s) (2^517 ||| 2^1651) (2^449) := propagate (add 452 (c14 s h eq) (add 2081 (c202 s h eq) (add 686 (c57 s h eq) (add 497 (c26 s h eq) (add 722 (c64 s h eq) (add 566 (c41 s h eq) (add 533 (c31 s h eq) (add 470 (c20 s h eq) (add 536 (c33 s h eq) (add 2084 (c203 s h eq) (add 638 (c49 s h eq) (add 518 (c329 s h eq) (add 542 (c330 s h eq) (add 548 (c332 s h eq) (add 554 (c333 s h eq) (add 500 (c328 s h eq) (add 545 (c331 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c457 : Cut (present s) (2^541) (2^449) := propagate (add 452 (c14 s h eq) (add 2081 (c202 s h eq) (add 686 (c57 s h eq) (add 497 (c26 s h eq) (add 722 (c64 s h eq) (add 566 (c41 s h eq) (add 533 (c31 s h eq) (add 470 (c20 s h eq) (add 536 (c33 s h eq) (add 2084 (c203 s h eq) (add 638 (c49 s h eq) (add 500 (c334 s h eq) (add 518 (c335 s h eq) (add 542 (c336 s h eq) (add 545 (c337 s h eq) (add 548 (c338 s h eq) (add 554 (c339 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c458 : Cut (present s) (2^544 ||| 2^554) (2^534 ||| 2^522) := propagate (add 642 (c50 s h eq) (add 648 (c51 s h eq) (add 531 (c29 s h eq) (add 660 (c52 s h eq) (add 405 (c9 s h eq) (add 537 (c34 s h eq) (add 675 (c53 s h eq) (add 549 (c35 s h eq) (add 678 (c54 s h eq) (add 552 (c36 s h eq) (add 426 (c10 s h eq) (add 684 (c55 s h eq) (add 558 (c38 s h eq) (add 687 (c58 s h eq) (add 690 (c59 s h eq) (add 564 (c39 s h eq) (add 567 (c42 s h eq) (add 696 (c60 s h eq) (add 441 (c11 s h eq) (add 570 (c43 s h eq) (add 450 (c12 s h eq) (add 1989 (c200 s h eq) (add 708 (c61 s h eq) (add 453 (c15 s h eq) (add 459 (c16 s h eq) (add 462 (c17 s h eq) (add 720 (c62 s h eq) (add 594 (c44 s h eq) (add 723 (c65 s h eq) (add 468 (c18 s h eq) (add 726 (c66 s h eq) (add 471 (c21 s h eq) (add 474 (c22 s h eq) (add 612 (c45 s h eq) (add 489 (c23 s h eq) (add 495 (c24 s h eq) (add 2037 (c201 s h eq) (add 501 (c27 s h eq) (add 630 (c46 s h eq) (add 507 (c28 s h eq) (add 636 (c47 s h eq) (add 543 (c354 s h eq) (add 447 (c346 s h eq) (add 423 (c345 s h eq) (add 498 (c347 s h eq) (add 510 (c348 s h eq) (add 516 (c349 s h eq) (add 519 (c350 s h eq) (add 540 (c353 s h eq) (add 546 (c355 s h eq) (add 555 (c356 s h eq) (add 591 (c357 s h eq) (add 627 (c358 s h eq) (add 639 (c359 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c459 : Cut (present s) (2^1582 ||| 2^1781) (2^1605 ||| 2^813 ||| 2^801) := propagate (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 1737 (c452 s h eq) (add 1599 (c409 s h eq) (add 789 (c215 s h eq) (add 825 (c287 s h eq) (add 894 (c364 s h eq) (add 1581 (c388 s h eq) (add 1557 (c6 s h) (add 843 (c212 s h eq) (add 897 (c213 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c460 : Cut (present s) (2^825 ||| 2^1557 ||| 2^1558) (2^803) := propagate (add 2435 (c210 s h eq) (add 809 (c69 s h eq) (add 812 (c72 s h eq) (add 2351 (c206 s h eq) (add 2387 (c208 s h eq) (add 971 (c106 s h eq) (add 992 (c115 s h eq) (add 848 (c76 s h eq) (add 989 (c112 s h eq) (add 851 (c79 s h eq) (add 893 (c92 s h eq) (add 875 (c86 s h eq) (add 901 (c93 s h eq) (add 904 (c94 s h eq) (add 1033 (c123 s h eq) (add 907 (c95 s h eq) (add 1036 (c124 s h eq) (add 910 (c96 s h eq) (add 1039 (c125 s h eq) (add 916 (c97 s h eq) (add 919 (c98 s h eq) (add 922 (c99 s h eq) (add 1060 (c126 s h eq) (add 1063 (c127 s h eq) (add 937 (c100 s h eq) (add 1066 (c128 s h eq) (add 811 (c71 s h eq) (add 940 (c101 s h eq) (add 2350 (c205 s h eq) (add 943 (c102 s h eq) (add 946 (c103 s h eq) (add 1081 (c129 s h eq) (add 1084 (c130 s h eq) (add 1087 (c131 s h eq) (add 835 (c73 s h eq) (add 2374 (c207 s h eq) (add 970 (c105 s h eq) (add 2518 (c211 s h eq) (add 847 (c75 s h eq) (add 976 (c107 s h eq) (add 850 (c78 s h eq) (add 979 (c108 s h eq) (add 2422 (c209 s h eq) (add 853 (c80 s h eq) (add 982 (c109 s h eq) (add 856 (c81 s h eq) (add 859 (c82 s h eq) (add 988 (c111 s h eq) (add 862 (c83 s h eq) (add 991 (c114 s h eq) (add 997 (c117 s h eq) (add 1000 (c118 s h eq) (add 874 (c85 s h eq) (add 1003 (c119 s h eq) (add 880 (c87 s h eq) (add 883 (c88 s h eq) (add 1012 (c120 s h eq) (add 1018 (c122 s h eq) (add 886 (c89 s h eq) (add 1015 (c121 s h eq) (add 892 (c91 s h eq) (add 815 (c296 s h eq) (add 791 (c295 s h eq) (add 814 (c299 s h eq) (add 790 (c298 s h eq) (add 808 (c370 s h eq) (add 844 (c302 s h eq) (add 899 (c226 s h eq) (add 827 (c290 s h eq) (add 845 (c291 s h eq) (add 802 (c292 s h eq) (add 826 (c294 s h eq) (add 832 (c300 s h eq) (add 838 (c301 s h eq) (add 896 (c5 s h) (add 895 (c232 s h eq) (add 898 (c233 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c461 : Cut (present s) (2^827 ||| 2^1557 ||| 2^1558) (2^898 ||| 2^895 ||| 2^802) := propagate (add 901 (c93 s h eq) (add 904 (c94 s h eq) (add 1033 (c123 s h eq) (add 907 (c95 s h eq) (add 1036 (c124 s h eq) (add 910 (c96 s h eq) (add 1039 (c125 s h eq) (add 916 (c97 s h eq) (add 919 (c98 s h eq) (add 922 (c99 s h eq) (add 1060 (c126 s h eq) (add 1063 (c127 s h eq) (add 937 (c100 s h eq) (add 1066 (c128 s h eq) (add 811 (c71 s h eq) (add 940 (c101 s h eq) (add 2350 (c205 s h eq) (add 943 (c102 s h eq) (add 946 (c103 s h eq) (add 1081 (c129 s h eq) (add 1084 (c130 s h eq) (add 1087 (c131 s h eq) (add 835 (c73 s h eq) (add 2374 (c207 s h eq) (add 970 (c105 s h eq) (add 2518 (c211 s h eq) (add 847 (c75 s h eq) (add 976 (c107 s h eq) (add 850 (c78 s h eq) (add 979 (c108 s h eq) (add 2422 (c209 s h eq) (add 853 (c80 s h eq) (add 982 (c109 s h eq) (add 856 (c81 s h eq) (add 859 (c82 s h eq) (add 988 (c111 s h eq) (add 862 (c83 s h eq) (add 991 (c114 s h eq) (add 997 (c117 s h eq) (add 1000 (c118 s h eq) (add 874 (c85 s h eq) (add 1003 (c119 s h eq) (add 880 (c87 s h eq) (add 883 (c88 s h eq) (add 1012 (c120 s h eq) (add 1018 (c122 s h eq) (add 886 (c89 s h eq) (add 1015 (c121 s h eq) (add 892 (c91 s h eq) (add 814 (c299 s h eq) (add 790 (c298 s h eq) (add 808 (c370 s h eq) (add 844 (c302 s h eq) (add 826 (c257 s h eq) (add 838 (c261 s h eq) (add 832 (c373 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c462 : Cut (present s) (2^1557 ||| 2^1558) (2^813 ||| 2^803 ||| 2^801) := propagate (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 2435 (c210 s h eq) (add 809 (c69 s h eq) (add 812 (c72 s h eq) (add 2351 (c206 s h eq) (add 2387 (c208 s h eq) (add 971 (c106 s h eq) (add 992 (c115 s h eq) (add 848 (c76 s h eq) (add 989 (c112 s h eq) (add 851 (c79 s h eq) (add 893 (c92 s h eq) (add 875 (c86 s h eq) (add 901 (c93 s h eq) (add 904 (c94 s h eq) (add 1033 (c123 s h eq) (add 907 (c95 s h eq) (add 1036 (c124 s h eq) (add 910 (c96 s h eq) (add 1039 (c125 s h eq) (add 916 (c97 s h eq) (add 919 (c98 s h eq) (add 922 (c99 s h eq) (add 1060 (c126 s h eq) (add 1063 (c127 s h eq) (add 937 (c100 s h eq) (add 1066 (c128 s h eq) (add 811 (c71 s h eq) (add 940 (c101 s h eq) (add 2350 (c205 s h eq) (add 943 (c102 s h eq) (add 946 (c103 s h eq) (add 1081 (c129 s h eq) (add 1084 (c130 s h eq) (add 1087 (c131 s h eq) (add 835 (c73 s h eq) (add 2374 (c207 s h eq) (add 970 (c105 s h eq) (add 2518 (c211 s h eq) (add 847 (c75 s h eq) (add 976 (c107 s h eq) (add 850 (c78 s h eq) (add 979 (c108 s h eq) (add 2422 (c209 s h eq) (add 853 (c80 s h eq) (add 982 (c109 s h eq) (add 856 (c81 s h eq) (add 859 (c82 s h eq) (add 988 (c111 s h eq) (add 862 (c83 s h eq) (add 991 (c114 s h eq) (add 997 (c117 s h eq) (add 1000 (c118 s h eq) (add 874 (c85 s h eq) (add 1003 (c119 s h eq) (add 880 (c87 s h eq) (add 883 (c88 s h eq) (add 1012 (c120 s h eq) (add 1018 (c122 s h eq) (add 886 (c89 s h eq) (add 1015 (c121 s h eq) (add 892 (c91 s h eq) (add 899 (c226 s h eq) (add 897 (c213 s h eq) (add 843 (c212 s h eq) (add 844 (c302 s h eq) (add 808 (c370 s h eq) (add 789 (c214 s h eq) (add 790 (c298 s h eq) (add 814 (c299 s h eq) (add 791 (c295 s h eq) (add 815 (c296 s h eq) (add 825 (c460 s h eq) (add 894 (c3 s h) (add 802 (c368 s h eq) (add 896 (c369 s h eq) (add 895 (c374 s h eq) (add 898 (c375 s h eq) (add 827 (c461 s h eq) (add 845 (c5 s h) (add 826 (c258 s h eq) (add 832 (c268 s h eq) (add 838 (c269 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c463 : Cut (present s) (2^544 ||| 2^1651) (2^554 ||| 2^449) := propagate (add 452 (c14 s h eq) (add 2081 (c202 s h eq) (add 686 (c57 s h eq) (add 497 (c26 s h eq) (add 722 (c64 s h eq) (add 566 (c41 s h eq) (add 533 (c31 s h eq) (add 470 (c20 s h eq) (add 536 (c33 s h eq) (add 2084 (c203 s h eq) (add 638 (c49 s h eq) (add 548 (c344 s h eq) (add 545 (c343 s h eq) (add 542 (c342 s h eq) (add 500 (c340 s h eq) (add 518 (c341 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c464 : Cut (present s) (2^813 ||| 2^1781) (2^1738 ||| 2^1651 ||| 2^1605) := propagate (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 2350 (c205 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 2374 (c207 s h eq) (add 2518 (c211 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 2422 (c209 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 2349 (c204 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 1606 (c454 s h eq) (add 1737 (c452 s h eq) (add 1599 (c409 s h eq) (add 1600 (c255 s h eq) (add 1582 (c244 s h eq) (add 1581 (c393 s h eq) (add 1558 (c7 s h) (add 1557 (c6 s h) (add 0 (c243 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c465 : Cut (present s) (2^1557 ||| 2^1558) (2^813 ||| 2^803) := propagate (add 801 (c462 s h eq) (add 0 (c235 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c466 : Cut (present s) (2^1558 ||| 2^1781) (2^1605 ||| 2^813 ||| 2^803) := propagate (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 1737 (c452 s h eq) (add 1599 (c409 s h eq) (add 897 (c408 s h eq) (add 1557 (c465 s h eq) (add 1581 (c6 s h) (add 789 (c392 s h eq) (add 825 (c394 s h eq) (add 843 (c395 s h eq) (add 894 (c396 s h eq) (add 801 (c399 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c467 : Cut (present s) (2^1651 ||| 2^1781) 0 := propagate (add 451 (c13 s h eq) (add 553 (c37 s h eq) (add 685 (c56 s h eq) (add 721 (c63 s h eq) (add 496 (c25 s h eq) (add 565 (c40 s h eq) (add 733 (c67 s h eq) (add 532 (c30 s h eq) (add 469 (c19 s h eq) (add 535 (c32 s h eq) (add 637 (c48 s h eq) (add 449 (c361 s h eq) (add 541 (c457 s h eq) (add 522 (c362 s h eq) (add 448 (c360 s h eq) (add 499 (c316 s h eq) (add 547 (c317 s h eq) (add 517 (c456 s h eq) (add 544 (c1 s h) (add 554 (c463 s h eq) (add 534 (c352 s h eq) (add 0 (c458 s h eq) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c468 : Cut (present s) (2^1557 ||| 2^1558) (2^894 ||| 2^825 ||| 2^813 ||| 2^801) := propagate (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 897 (c408 s h eq) (add 843 (c212 s h eq) (add 789 (c214 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c469 : Cut (present s) (2^1781) (2^1738 ||| 2^1605 ||| 2^801) := propagate (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 2350 (c205 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 2374 (c207 s h eq) (add 2518 (c211 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 2422 (c209 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 1651 (c467 s h eq) (add 1606 (c454 s h eq) (add 1737 (c452 s h eq) (add 1599 (c409 s h eq) (add 1600 (c255 s h eq) (add 813 (c464 s h eq) (add 1582 (c459 s h eq) (add 1558 (c7 s h) (add 897 (c408 s h eq) (add 803 (c466 s h eq) (add 825 (c289 s h eq) (add 894 (c367 s h eq) (add 1557 (c468 s h eq) (add 1581 (c6 s h) (add 789 (c392 s h eq) (add 843 (c395 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c470 : Cut (present s) (2^1781) (2^1738 ||| 2^801) := propagate (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 2435 (c210 s h eq) (add 809 (c69 s h eq) (add 812 (c72 s h eq) (add 2351 (c206 s h eq) (add 2387 (c208 s h eq) (add 971 (c106 s h eq) (add 992 (c115 s h eq) (add 848 (c76 s h eq) (add 989 (c112 s h eq) (add 851 (c79 s h eq) (add 893 (c92 s h eq) (add 875 (c86 s h eq) (add 901 (c93 s h eq) (add 904 (c94 s h eq) (add 1033 (c123 s h eq) (add 907 (c95 s h eq) (add 1036 (c124 s h eq) (add 910 (c96 s h eq) (add 1039 (c125 s h eq) (add 916 (c97 s h eq) (add 919 (c98 s h eq) (add 922 (c99 s h eq) (add 1060 (c126 s h eq) (add 1063 (c127 s h eq) (add 937 (c100 s h eq) (add 1066 (c128 s h eq) (add 811 (c71 s h eq) (add 940 (c101 s h eq) (add 2350 (c205 s h eq) (add 943 (c102 s h eq) (add 946 (c103 s h eq) (add 1081 (c129 s h eq) (add 1084 (c130 s h eq) (add 1087 (c131 s h eq) (add 835 (c73 s h eq) (add 2374 (c207 s h eq) (add 970 (c105 s h eq) (add 2518 (c211 s h eq) (add 847 (c75 s h eq) (add 976 (c107 s h eq) (add 850 (c78 s h eq) (add 979 (c108 s h eq) (add 2422 (c209 s h eq) (add 853 (c80 s h eq) (add 982 (c109 s h eq) (add 856 (c81 s h eq) (add 859 (c82 s h eq) (add 988 (c111 s h eq) (add 862 (c83 s h eq) (add 991 (c114 s h eq) (add 997 (c117 s h eq) (add 1000 (c118 s h eq) (add 874 (c85 s h eq) (add 1003 (c119 s h eq) (add 880 (c87 s h eq) (add 883 (c88 s h eq) (add 1012 (c120 s h eq) (add 1018 (c122 s h eq) (add 886 (c89 s h eq) (add 1015 (c121 s h eq) (add 892 (c91 s h eq) (add 1651 (c467 s h eq) (add 1606 (c454 s h eq) (add 1600 (c255 s h eq) (add 1605 (c469 s h eq) (add 1582 (c419 s h eq) (add 789 (c422 s h eq) (add 825 (c423 s h eq) (add 843 (c424 s h eq) (add 894 (c425 s h eq) (add 897 (c426 s h eq) (add 791 (c427 s h eq) (add 790 (c428 s h eq) (add 808 (c429 s h eq) (add 827 (c430 s h eq) (add 826 (c431 s h eq) (add 896 (c432 s h eq) (add 1558 (c7 s h) (add 813 (c3 s h) (add 899 (c297 s h eq) (add 844 (c302 s h eq) (add 803 (c247 s h eq) (add 815 (c248 s h eq) (add 802 (c250 s h eq) (add 814 (c252 s h eq) (add 832 (c253 s h eq) (add 838 (c254 s h eq) (add 845 (c5 s h) (add 895 (c271 s h eq) (add 898 (c272 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c471 : Cut (present s) (2^547 ||| 2^1781) 0 := propagate (add 801 (c234 s h eq) (add 1738 (c387 s h eq) (add 0 (c470 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c472 : Cut (present s) (2^1781) 0 := propagate (add 2435 (c210 s h eq) (add 809 (c69 s h eq) (add 812 (c72 s h eq) (add 2351 (c206 s h eq) (add 2387 (c208 s h eq) (add 971 (c106 s h eq) (add 992 (c115 s h eq) (add 848 (c76 s h eq) (add 989 (c112 s h eq) (add 851 (c79 s h eq) (add 893 (c92 s h eq) (add 875 (c86 s h eq) (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 2349 (c204 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 448 (c360 s h eq) (add 1599 (c409 s h eq) (add 1737 (c452 s h eq) (add 547 (c471 s h eq) (add 1738 (c455 s h eq) (add 801 (c470 s h eq) (add 803 (c237 s h eq) (add 815 (c238 s h eq) (add 827 (c239 s h eq) (add 845 (c240 s h eq) (add 896 (c241 s h eq) (add 899 (c242 s h eq) (add 791 (c5 s h) (add 1557 (c236 s h eq) (add 1581 (c398 s h eq) (add 1605 (c427 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c473 : Cut (present s) (2^801) 0 := propagate (add 2435 (c210 s h eq) (add 809 (c69 s h eq) (add 812 (c72 s h eq) (add 2351 (c206 s h eq) (add 2387 (c208 s h eq) (add 971 (c106 s h eq) (add 992 (c115 s h eq) (add 848 (c76 s h eq) (add 989 (c112 s h eq) (add 851 (c79 s h eq) (add 893 (c92 s h eq) (add 875 (c86 s h eq) (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 2349 (c204 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 803 (c237 s h eq) (add 815 (c238 s h eq) (add 827 (c239 s h eq) (add 845 (c240 s h eq) (add 896 (c241 s h eq) (add 899 (c242 s h eq) (add 1737 (c436 s h eq) (add 791 (c5 s h) (add 1557 (c236 s h eq) (add 1581 (c398 s h eq) (add 1599 (c405 s h eq) (add 1605 (c427 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c474 : Cut (present s) (2^791 ||| 2^1557 ||| 2^1600) 0 := propagate (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 897 (c213 s h eq) (add 843 (c212 s h eq) (add 813 (c246 s h eq) (add 789 (c218 s h eq) (add 825 (c306 s h eq) (add 894 (c365 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c475 : Cut (present s) (2^791) (2^1738 ||| 2^1606 ||| 2^1605 ||| 2^803) := propagate (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 2350 (c205 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 2374 (c207 s h eq) (add 2518 (c211 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 2422 (c209 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 789 (c218 s h eq) (add 813 (c246 s h eq) (add 1651 (c318 s h eq) (add 1581 (c398 s h eq) (add 1599 (c405 s h eq) (add 1737 (c437 s h eq) (add 1557 (c6 s h) (add 843 (c212 s h eq) (add 897 (c213 s h eq) (add 1558 (c465 s h eq) (add 1600 (c474 s h eq) (add 1582 (c7 s h) (add 825 (c287 s h eq) (add 894 (c364 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c476 : Cut (present s) (2^815 ||| 2^1557 ||| 2^1582) 0 := propagate (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 897 (c213 s h eq) (add 843 (c212 s h eq) (add 813 (c248 s h eq) (add 789 (c220 s h eq) (add 825 (c287 s h eq) (add 894 (c364 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c477 : Cut (present s) (2^815 ||| 2^1557) (2^1738 ||| 2^1606 ||| 2^803) := propagate (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 901 (c93 s h eq) (add 904 (c94 s h eq) (add 1033 (c123 s h eq) (add 907 (c95 s h eq) (add 1036 (c124 s h eq) (add 910 (c96 s h eq) (add 1039 (c125 s h eq) (add 916 (c97 s h eq) (add 919 (c98 s h eq) (add 922 (c99 s h eq) (add 1060 (c126 s h eq) (add 1063 (c127 s h eq) (add 937 (c100 s h eq) (add 1066 (c128 s h eq) (add 811 (c71 s h eq) (add 940 (c101 s h eq) (add 2350 (c205 s h eq) (add 943 (c102 s h eq) (add 946 (c103 s h eq) (add 1081 (c129 s h eq) (add 1084 (c130 s h eq) (add 1087 (c131 s h eq) (add 835 (c73 s h eq) (add 2374 (c207 s h eq) (add 970 (c105 s h eq) (add 2518 (c211 s h eq) (add 847 (c75 s h eq) (add 976 (c107 s h eq) (add 850 (c78 s h eq) (add 979 (c108 s h eq) (add 2422 (c209 s h eq) (add 853 (c80 s h eq) (add 982 (c109 s h eq) (add 856 (c81 s h eq) (add 859 (c82 s h eq) (add 988 (c111 s h eq) (add 862 (c83 s h eq) (add 991 (c114 s h eq) (add 997 (c117 s h eq) (add 1000 (c118 s h eq) (add 874 (c85 s h eq) (add 1003 (c119 s h eq) (add 880 (c87 s h eq) (add 883 (c88 s h eq) (add 1012 (c120 s h eq) (add 1018 (c122 s h eq) (add 886 (c89 s h eq) (add 1015 (c121 s h eq) (add 892 (c91 s h eq) (add 1651 (c319 s h eq) (add 838 (c313 s h eq) (add 832 (c312 s h eq) (add 814 (c311 s h eq) (add 808 (c310 s h eq) (add 802 (c309 s h eq) (add 790 (c308 s h eq) (add 813 (c248 s h eq) (add 789 (c220 s h eq) (add 843 (c212 s h eq) (add 897 (c213 s h eq) (add 1558 (c465 s h eq) (add 1582 (c476 s h eq) (add 1600 (c7 s h) (add 844 (c229 s h eq) (add 894 (c365 s h eq) (add 825 (c3 s h) (add 826 (c294 s h eq) (add 895 (c314 s h eq) (add 898 (c315 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c478 : Cut (present s) (2^815 ||| 2^825) 0 := propagate (add 901 (c93 s h eq) (add 904 (c94 s h eq) (add 1033 (c123 s h eq) (add 907 (c95 s h eq) (add 1036 (c124 s h eq) (add 910 (c96 s h eq) (add 1039 (c125 s h eq) (add 916 (c97 s h eq) (add 919 (c98 s h eq) (add 922 (c99 s h eq) (add 1060 (c126 s h eq) (add 1063 (c127 s h eq) (add 937 (c100 s h eq) (add 1066 (c128 s h eq) (add 811 (c71 s h eq) (add 940 (c101 s h eq) (add 2350 (c205 s h eq) (add 943 (c102 s h eq) (add 946 (c103 s h eq) (add 1081 (c129 s h eq) (add 1084 (c130 s h eq) (add 1087 (c131 s h eq) (add 835 (c73 s h eq) (add 2374 (c207 s h eq) (add 970 (c105 s h eq) (add 2518 (c211 s h eq) (add 847 (c75 s h eq) (add 976 (c107 s h eq) (add 850 (c78 s h eq) (add 979 (c108 s h eq) (add 2422 (c209 s h eq) (add 853 (c80 s h eq) (add 982 (c109 s h eq) (add 856 (c81 s h eq) (add 859 (c82 s h eq) (add 988 (c111 s h eq) (add 862 (c83 s h eq) (add 991 (c114 s h eq) (add 997 (c117 s h eq) (add 1000 (c118 s h eq) (add 874 (c85 s h eq) (add 1003 (c119 s h eq) (add 880 (c87 s h eq) (add 883 (c88 s h eq) (add 1012 (c120 s h eq) (add 1018 (c122 s h eq) (add 886 (c89 s h eq) (add 1015 (c121 s h eq) (add 892 (c91 s h eq) (add 838 (c313 s h eq) (add 832 (c312 s h eq) (add 814 (c311 s h eq) (add 808 (c310 s h eq) (add 802 (c309 s h eq) (add 790 (c308 s h eq) (add 826 (c294 s h eq) (add 895 (c314 s h eq) (add 898 (c315 s h eq) (add 844 (c323 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c479 : Cut (present s) (2^843) (2^1737 ||| 2^1605 ||| 2^1557) := propagate (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 2349 (c204 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 1581 (c395 s h eq) (add 1599 (c406 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c480 : Cut (present s) (2^897) (2^1737 ||| 2^1605 ||| 2^1557) := propagate (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 2349 (c204 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 1581 (c397 s h eq) (add 1599 (c413 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c481 : Cut (present s) (2^815) (2^1738 ||| 2^1606 ||| 2^1605 ||| 2^803) := propagate (add 801 (c473 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 2349 (c204 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 789 (c220 s h eq) (add 813 (c248 s h eq) (add 1737 (c439 s h eq) (add 1557 (c477 s h eq) (add 825 (c478 s h eq) (add 843 (c479 s h eq) (add 897 (c480 s h eq) (add 894 (c3 s h) (add 1581 (c396 s h eq) (add 1599 (c407 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c482 : Cut (present s) (2^517 ||| 2^827 ||| 2^894) (2^1738 ||| 2^1605 ||| 2^813 ||| 2^803) := propagate (add 901 (c93 s h eq) (add 904 (c94 s h eq) (add 1033 (c123 s h eq) (add 907 (c95 s h eq) (add 1036 (c124 s h eq) (add 910 (c96 s h eq) (add 1039 (c125 s h eq) (add 916 (c97 s h eq) (add 919 (c98 s h eq) (add 922 (c99 s h eq) (add 1060 (c126 s h eq) (add 1063 (c127 s h eq) (add 937 (c100 s h eq) (add 1066 (c128 s h eq) (add 811 (c71 s h eq) (add 940 (c101 s h eq) (add 943 (c102 s h eq) (add 946 (c103 s h eq) (add 1081 (c129 s h eq) (add 1084 (c130 s h eq) (add 1087 (c131 s h eq) (add 835 (c73 s h eq) (add 970 (c105 s h eq) (add 847 (c75 s h eq) (add 976 (c107 s h eq) (add 850 (c78 s h eq) (add 979 (c108 s h eq) (add 853 (c80 s h eq) (add 982 (c109 s h eq) (add 856 (c81 s h eq) (add 859 (c82 s h eq) (add 988 (c111 s h eq) (add 862 (c83 s h eq) (add 991 (c114 s h eq) (add 997 (c117 s h eq) (add 1000 (c118 s h eq) (add 874 (c85 s h eq) (add 1003 (c119 s h eq) (add 880 (c87 s h eq) (add 883 (c88 s h eq) (add 1012 (c120 s h eq) (add 1018 (c122 s h eq) (add 886 (c89 s h eq) (add 1015 (c121 s h eq) (add 892 (c91 s h eq) (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 2349 (c204 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 2350 (c205 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 2374 (c207 s h eq) (add 2518 (c211 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 2422 (c209 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 1737 (c440 s h eq) (add 844 (c262 s h eq) (add 838 (c261 s h eq) (add 808 (c260 s h eq) (add 802 (c259 s h eq) (add 826 (c257 s h eq) (add 1606 (c274 s h eq) (add 1582 (c364 s h eq) (add 1600 (c365 s h eq) (add 895 (c374 s h eq) (add 898 (c375 s h eq) (add 1581 (c396 s h eq) (add 1599 (c407 s h eq) (add 790 (c371 s h eq) (add 814 (c372 s h eq) (add 832 (c4 s h) (add 1557 (c6 s h) (add 449 (c380 s h eq) (add 1558 (c465 s h eq) (add 1651 (c456 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c483 : Cut (present s) (2^827 ||| 2^1557) (2^1738 ||| 2^1606 ||| 2^894 ||| 2^813 ||| 2^803) := propagate (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 2350 (c205 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 2374 (c207 s h eq) (add 2518 (c211 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 2422 (c209 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 825 (c290 s h eq) (add 843 (c212 s h eq) (add 897 (c213 s h eq) (add 1558 (c465 s h eq) (add 789 (c3 s h) (add 1582 (c215 s h eq) (add 1651 (c217 s h eq) (add 1600 (c224 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c484 : Cut (present s) (2^517 ||| 2^827) (2^1738 ||| 2^1605 ||| 2^813 ||| 2^803) := propagate (add 801 (c473 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 2349 (c204 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 1737 (c440 s h eq) (add 825 (c290 s h eq) (add 1606 (c274 s h eq) (add 894 (c482 s h eq) (add 1557 (c483 s h eq) (add 843 (c479 s h eq) (add 897 (c480 s h eq) (add 789 (c3 s h) (add 1581 (c392 s h eq) (add 1599 (c404 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c485 : Cut (present s) (2^517 ||| 2^827) (2^1738 ||| 2^1605 ||| 2^803) := propagate (add 901 (c93 s h eq) (add 904 (c94 s h eq) (add 1033 (c123 s h eq) (add 907 (c95 s h eq) (add 1036 (c124 s h eq) (add 910 (c96 s h eq) (add 1039 (c125 s h eq) (add 916 (c97 s h eq) (add 919 (c98 s h eq) (add 922 (c99 s h eq) (add 1060 (c126 s h eq) (add 1063 (c127 s h eq) (add 937 (c100 s h eq) (add 1066 (c128 s h eq) (add 811 (c71 s h eq) (add 940 (c101 s h eq) (add 2350 (c205 s h eq) (add 943 (c102 s h eq) (add 946 (c103 s h eq) (add 1081 (c129 s h eq) (add 1084 (c130 s h eq) (add 1087 (c131 s h eq) (add 835 (c73 s h eq) (add 2374 (c207 s h eq) (add 970 (c105 s h eq) (add 2518 (c211 s h eq) (add 847 (c75 s h eq) (add 976 (c107 s h eq) (add 850 (c78 s h eq) (add 979 (c108 s h eq) (add 2422 (c209 s h eq) (add 853 (c80 s h eq) (add 982 (c109 s h eq) (add 856 (c81 s h eq) (add 859 (c82 s h eq) (add 988 (c111 s h eq) (add 862 (c83 s h eq) (add 991 (c114 s h eq) (add 997 (c117 s h eq) (add 1000 (c118 s h eq) (add 874 (c85 s h eq) (add 1003 (c119 s h eq) (add 880 (c87 s h eq) (add 883 (c88 s h eq) (add 1012 (c120 s h eq) (add 1018 (c122 s h eq) (add 886 (c89 s h eq) (add 1015 (c121 s h eq) (add 892 (c91 s h eq) (add 826 (c257 s h eq) (add 802 (c259 s h eq) (add 808 (c260 s h eq) (add 838 (c261 s h eq) (add 844 (c262 s h eq) (add 813 (c484 s h eq) (add 790 (c249 s h eq) (add 814 (c252 s h eq) (add 832 (c253 s h eq) (add 895 (c263 s h eq) (add 898 (c264 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c486 : Cut (present s) (2^813 ||| 2^845) 0 := propagate (add 901 (c93 s h eq) (add 904 (c94 s h eq) (add 1033 (c123 s h eq) (add 907 (c95 s h eq) (add 1036 (c124 s h eq) (add 910 (c96 s h eq) (add 1039 (c125 s h eq) (add 916 (c97 s h eq) (add 919 (c98 s h eq) (add 922 (c99 s h eq) (add 1060 (c126 s h eq) (add 1063 (c127 s h eq) (add 937 (c100 s h eq) (add 1066 (c128 s h eq) (add 811 (c71 s h eq) (add 940 (c101 s h eq) (add 2350 (c205 s h eq) (add 943 (c102 s h eq) (add 946 (c103 s h eq) (add 1081 (c129 s h eq) (add 1084 (c130 s h eq) (add 1087 (c131 s h eq) (add 835 (c73 s h eq) (add 2374 (c207 s h eq) (add 970 (c105 s h eq) (add 2518 (c211 s h eq) (add 847 (c75 s h eq) (add 976 (c107 s h eq) (add 850 (c78 s h eq) (add 979 (c108 s h eq) (add 2422 (c209 s h eq) (add 853 (c80 s h eq) (add 982 (c109 s h eq) (add 856 (c81 s h eq) (add 859 (c82 s h eq) (add 988 (c111 s h eq) (add 862 (c83 s h eq) (add 991 (c114 s h eq) (add 997 (c117 s h eq) (add 1000 (c118 s h eq) (add 874 (c85 s h eq) (add 1003 (c119 s h eq) (add 880 (c87 s h eq) (add 883 (c88 s h eq) (add 1012 (c120 s h eq) (add 1018 (c122 s h eq) (add 886 (c89 s h eq) (add 1015 (c121 s h eq) (add 892 (c91 s h eq) (add 844 (c270 s h eq) (add 838 (c269 s h eq) (add 832 (c268 s h eq) (add 802 (c267 s h eq) (add 790 (c266 s h eq) (add 826 (c258 s h eq) (add 808 (c251 s h eq) (add 814 (c252 s h eq) (add 895 (c271 s h eq) (add 898 (c272 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c487 : Cut (present s) (2^1737) (2^1738 ||| 2^1651 ||| 2^1606) := propagate (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 2350 (c205 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 2374 (c207 s h eq) (add 2518 (c211 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 2422 (c209 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 1793 (c190 s h eq) (add 1796 (c191 s h eq) (add 1670 (c164 s h eq) (add 1799 (c192 s h eq) (add 1673 (c165 s h eq) (add 1676 (c166 s h eq) (add 1685 (c167 s h eq) (add 1688 (c168 s h eq) (add 1691 (c169 s h eq) (add 1694 (c170 s h eq) (add 2081 (c202 s h eq) (add 1697 (c171 s h eq) (add 2084 (c203 s h eq) (add 1571 (c134 s h eq) (add 1700 (c172 s h eq) (add 1829 (c193 s h eq) (add 1703 (c173 s h eq) (add 1832 (c194 s h eq) (add 1835 (c195 s h eq) (add 1580 (c139 s h eq) (add 2351 (c206 s h eq) (add 1838 (c196 s h eq) (add 1841 (c197 s h eq) (add 1844 (c198 s h eq) (add 1847 (c199 s h eq) (add 1595 (c142 s h eq) (add 1604 (c145 s h eq) (add 1781 (c472 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c176 s h eq) (add 2387 (c208 s h eq) (add 1619 (c148 s h eq) (add 1748 (c179 s h eq) (add 1622 (c149 s h eq) (add 1751 (c182 s h eq) (add 1625 (c150 s h eq) (add 1628 (c151 s h eq) (add 2435 (c210 s h eq) (add 1631 (c152 s h eq) (add 1760 (c183 s h eq) (add 1766 (c184 s h eq) (add 1769 (c185 s h eq) (add 1643 (c155 s h eq) (add 1772 (c186 s h eq) (add 1649 (c158 s h eq) (add 1790 (c189 s h eq) (add 1787 (c188 s h eq) (add 1655 (c162 s h eq) (add 1784 (c187 s h eq) (add 1661 (c163 s h eq) (add 1582 (c433 s h eq) (add 1600 (c434 s h eq) (add 1577 (c442 s h eq) (add 1583 (c443 s h eq) (add 1601 (c444 s h eq) (add 1664 (c447 s h eq) (add 1667 (c448 s h eq) (add 1679 (c449 s h eq) (add 1739 (c450 s h eq) (add 1757 (c451 s h eq) (add 1558 (c7 s h) (add 1652 (c303 s h eq) (add 1559 (c445 s h eq) (add 1607 (c446 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c488 : Cut (present s) (2^845) (2^1737 ||| 2^1605 ||| 2^1557 ||| 2^894) := propagate (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 813 (c486 s h eq) (add 825 (c291 s h eq) (add 789 (c225 s h eq) (add 843 (c479 s h eq) (add 897 (c480 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c489 : Cut (present s) (2^808 ||| 2^845) (2^1738 ||| 2^1606 ||| 2^1605) := propagate (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 813 (c486 s h eq) (add 825 (c291 s h eq) (add 789 (c225 s h eq) (add 1651 (c321 s h eq) (add 894 (c376 s h eq) (add 1737 (c487 s h eq) (add 1557 (c488 s h eq) (add 843 (c212 s h eq) (add 897 (c213 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c490 : Cut (present s) (2^814 ||| 2^845) (2^1605) := propagate (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 813 (c486 s h eq) (add 825 (c291 s h eq) (add 789 (c225 s h eq) (add 1737 (c441 s h eq) (add 894 (c377 s h eq) (add 1557 (c488 s h eq) (add 843 (c212 s h eq) (add 897 (c213 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c491 : Cut (present s) (2^845 ||| 2^1557) (2^894) := propagate (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 813 (c486 s h eq) (add 825 (c291 s h eq) (add 789 (c225 s h eq) (add 843 (c212 s h eq) (add 897 (c213 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c492 : Cut (present s) (2^1737) (2^1738 ||| 2^1606) := propagate (add 1651 (c435 s h eq) (add 0 (c487 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c493 : Cut (present s) (2^894) (2^844 ||| 2^838 ||| 2^832 ||| 2^826 ||| 2^814 ||| 2^808 ||| 2^802 ||| 2^790) := propagate (add 901 (c93 s h eq) (add 904 (c94 s h eq) (add 1033 (c123 s h eq) (add 907 (c95 s h eq) (add 1036 (c124 s h eq) (add 910 (c96 s h eq) (add 1039 (c125 s h eq) (add 916 (c97 s h eq) (add 919 (c98 s h eq) (add 922 (c99 s h eq) (add 1060 (c126 s h eq) (add 1063 (c127 s h eq) (add 937 (c100 s h eq) (add 1066 (c128 s h eq) (add 811 (c71 s h eq) (add 940 (c101 s h eq) (add 2350 (c205 s h eq) (add 943 (c102 s h eq) (add 946 (c103 s h eq) (add 1081 (c129 s h eq) (add 1084 (c130 s h eq) (add 1087 (c131 s h eq) (add 835 (c73 s h eq) (add 2374 (c207 s h eq) (add 970 (c105 s h eq) (add 2518 (c211 s h eq) (add 847 (c75 s h eq) (add 976 (c107 s h eq) (add 850 (c78 s h eq) (add 979 (c108 s h eq) (add 2422 (c209 s h eq) (add 853 (c80 s h eq) (add 982 (c109 s h eq) (add 856 (c81 s h eq) (add 859 (c82 s h eq) (add 988 (c111 s h eq) (add 862 (c83 s h eq) (add 991 (c114 s h eq) (add 997 (c117 s h eq) (add 1000 (c118 s h eq) (add 874 (c85 s h eq) (add 1003 (c119 s h eq) (add 880 (c87 s h eq) (add 883 (c88 s h eq) (add 1012 (c120 s h eq) (add 1018 (c122 s h eq) (add 886 (c89 s h eq) (add 1015 (c121 s h eq) (add 892 (c91 s h eq) (add 895 (c374 s h eq) (add 898 (c375 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c494 : Cut (present s) (2^845) (2^1738 ||| 2^1606 ||| 2^1605) := propagate (add 1737 (c492 s h eq) (add 826 (c258 s h eq) (add 790 (c266 s h eq) (add 802 (c267 s h eq) (add 832 (c268 s h eq) (add 838 (c269 s h eq) (add 844 (c270 s h eq) (add 808 (c489 s h eq) (add 814 (c490 s h eq) (add 894 (c493 s h eq) (add 1557 (c491 s h eq) (add 0 (c488 s h eq) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c495 : Cut (present s) (2^790 ||| 2^896) (2^897 ||| 2^843) := propagate (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 894 (c369 s h eq) (add 789 (c221 s h eq) (add 813 (c249 s h eq) (add 825 (c304 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c496 : Cut (present s) (2^814 ||| 2^896) (2^897 ||| 2^843) := propagate (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 894 (c369 s h eq) (add 789 (c223 s h eq) (add 813 (c252 s h eq) (add 825 (c305 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c497 : Cut (present s) (2^826 ||| 2^896) (2^897 ||| 2^843) := propagate (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 894 (c369 s h eq) (add 789 (c231 s h eq) (add 813 (c273 s h eq) (add 825 (c294 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c498 : Cut (present s) (2^517 ||| 2^832 ||| 2^896) (2^1738 ||| 2^1605 ||| 2^1557) := propagate (add 801 (c473 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 2349 (c204 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 2350 (c205 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 2374 (c207 s h eq) (add 2518 (c211 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 2422 (c209 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 1606 (c274 s h eq) (add 1737 (c492 s h eq) (add 897 (c480 s h eq) (add 843 (c479 s h eq) (add 894 (c369 s h eq) (add 789 (c227 s h eq) (add 813 (c253 s h eq) (add 825 (c3 s h) (add 1582 (c287 s h eq) (add 1581 (c394 s h eq) (add 1599 (c6 s h) (add 1600 (c402 s h eq) (add 449 (c411 s h eq) (add 1558 (c412 s h eq) (add 1651 (c456 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c499 : Cut (present s) (2^838) (2^897 ||| 2^894 ||| 2^843) := propagate (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 789 (c228 s h eq) (add 813 (c254 s h eq) (add 825 (c301 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c500 : Cut (present s) (2^789 ||| 2^844) (2^1738 ||| 2^1606) := propagate (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 2350 (c205 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 2374 (c207 s h eq) (add 2518 (c211 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 2422 (c209 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 1558 (c302 s h eq) (add 1600 (c229 s h eq) (add 1582 (c215 s h eq) (add 1651 (c217 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c501 : Cut (present s) (2^844) (2^1738 ||| 2^1606 ||| 2^897 ||| 2^894 ||| 2^843) := propagate (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 2350 (c205 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 2374 (c207 s h eq) (add 2518 (c211 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 2422 (c209 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 1600 (c229 s h eq) (add 1558 (c302 s h eq) (add 825 (c323 s h eq) (add 789 (c500 s h eq) (add 813 (c3 s h) (add 1582 (c244 s h eq) (add 1651 (c245 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c502 : Cut (present s) (2^517 ||| 2^896) (2^1738 ||| 2^1605 ||| 2^1557) := propagate (add 901 (c93 s h eq) (add 904 (c94 s h eq) (add 1033 (c123 s h eq) (add 907 (c95 s h eq) (add 1036 (c124 s h eq) (add 910 (c96 s h eq) (add 1039 (c125 s h eq) (add 916 (c97 s h eq) (add 919 (c98 s h eq) (add 922 (c99 s h eq) (add 1060 (c126 s h eq) (add 1063 (c127 s h eq) (add 937 (c100 s h eq) (add 1066 (c128 s h eq) (add 811 (c71 s h eq) (add 940 (c101 s h eq) (add 2350 (c205 s h eq) (add 943 (c102 s h eq) (add 946 (c103 s h eq) (add 1081 (c129 s h eq) (add 1084 (c130 s h eq) (add 1087 (c131 s h eq) (add 835 (c73 s h eq) (add 2374 (c207 s h eq) (add 970 (c105 s h eq) (add 2518 (c211 s h eq) (add 847 (c75 s h eq) (add 976 (c107 s h eq) (add 850 (c78 s h eq) (add 979 (c108 s h eq) (add 2422 (c209 s h eq) (add 853 (c80 s h eq) (add 982 (c109 s h eq) (add 856 (c81 s h eq) (add 859 (c82 s h eq) (add 988 (c111 s h eq) (add 862 (c83 s h eq) (add 991 (c114 s h eq) (add 997 (c117 s h eq) (add 1000 (c118 s h eq) (add 874 (c85 s h eq) (add 1003 (c119 s h eq) (add 880 (c87 s h eq) (add 883 (c88 s h eq) (add 1012 (c120 s h eq) (add 1018 (c122 s h eq) (add 886 (c89 s h eq) (add 1015 (c121 s h eq) (add 892 (c91 s h eq) (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 894 (c369 s h eq) (add 898 (c233 s h eq) (add 895 (c232 s h eq) (add 802 (c230 s h eq) (add 1606 (c274 s h eq) (add 1737 (c492 s h eq) (add 843 (c479 s h eq) (add 897 (c480 s h eq) (add 790 (c495 s h eq) (add 814 (c496 s h eq) (add 826 (c497 s h eq) (add 832 (c498 s h eq) (add 838 (c499 s h eq) (add 844 (c501 s h eq) (add 808 (c4 s h) (add 789 (c222 s h eq) (add 813 (c251 s h eq) (add 825 (c293 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c503 : Cut (present s) (2^808) (2^897 ||| 2^894 ||| 2^843) := propagate (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 789 (c222 s h eq) (add 813 (c251 s h eq) (add 825 (c293 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c504 : Cut (present s) (2^517 ||| 2^896) (2^1738 ||| 2^1605 ||| 2^803) := propagate (add 901 (c93 s h eq) (add 904 (c94 s h eq) (add 1033 (c123 s h eq) (add 907 (c95 s h eq) (add 1036 (c124 s h eq) (add 910 (c96 s h eq) (add 1039 (c125 s h eq) (add 916 (c97 s h eq) (add 919 (c98 s h eq) (add 922 (c99 s h eq) (add 1060 (c126 s h eq) (add 1063 (c127 s h eq) (add 937 (c100 s h eq) (add 1066 (c128 s h eq) (add 811 (c71 s h eq) (add 940 (c101 s h eq) (add 943 (c102 s h eq) (add 946 (c103 s h eq) (add 1081 (c129 s h eq) (add 1084 (c130 s h eq) (add 1087 (c131 s h eq) (add 835 (c73 s h eq) (add 970 (c105 s h eq) (add 847 (c75 s h eq) (add 976 (c107 s h eq) (add 850 (c78 s h eq) (add 979 (c108 s h eq) (add 853 (c80 s h eq) (add 982 (c109 s h eq) (add 856 (c81 s h eq) (add 859 (c82 s h eq) (add 988 (c111 s h eq) (add 862 (c83 s h eq) (add 991 (c114 s h eq) (add 997 (c117 s h eq) (add 1000 (c118 s h eq) (add 874 (c85 s h eq) (add 1003 (c119 s h eq) (add 880 (c87 s h eq) (add 883 (c88 s h eq) (add 1012 (c120 s h eq) (add 1018 (c122 s h eq) (add 886 (c89 s h eq) (add 1015 (c121 s h eq) (add 892 (c91 s h eq) (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 2350 (c205 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 2374 (c207 s h eq) (add 2518 (c211 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 2422 (c209 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 1606 (c274 s h eq) (add 802 (c230 s h eq) (add 895 (c232 s h eq) (add 898 (c233 s h eq) (add 894 (c369 s h eq) (add 1557 (c502 s h eq) (add 843 (c212 s h eq) (add 897 (c213 s h eq) (add 790 (c495 s h eq) (add 814 (c496 s h eq) (add 826 (c497 s h eq) (add 838 (c499 s h eq) (add 844 (c501 s h eq) (add 808 (c503 s h eq) (add 832 (c4 s h) (add 789 (c227 s h eq) (add 813 (c253 s h eq) (add 825 (c3 s h) (add 1558 (c465 s h eq) (add 1582 (c287 s h eq) (add 449 (c326 s h eq) (add 1600 (c307 s h eq) (add 1651 (c7 s h) (add 0 (c456 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c505 : Cut (present s) (2^517 ||| 2^899) (2^1738 ||| 2^1605) := propagate (add 452 (c14 s h eq) (add 2081 (c202 s h eq) (add 686 (c57 s h eq) (add 497 (c26 s h eq) (add 722 (c64 s h eq) (add 566 (c41 s h eq) (add 533 (c31 s h eq) (add 470 (c20 s h eq) (add 536 (c33 s h eq) (add 2084 (c203 s h eq) (add 638 (c49 s h eq) (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 2349 (c204 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 2350 (c205 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 2374 (c207 s h eq) (add 2518 (c211 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 2422 (c209 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 1606 (c274 s h eq) (add 1737 (c492 s h eq) (add 554 (c333 s h eq) (add 548 (c332 s h eq) (add 542 (c330 s h eq) (add 518 (c329 s h eq) (add 1557 (c226 s h eq) (add 1558 (c297 s h eq) (add 449 (c417 s h eq) (add 545 (c418 s h eq) (add 1651 (c456 s h eq) (add 500 (c2 s h) (add 1581 (c391 s h eq) (add 1599 (c6 s h) (add 1582 (c401 s h eq) (add 1600 (c402 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c506 : Cut (present s) (2^517) (2^1738 ||| 2^1605 ||| 2^896 ||| 2^803) := propagate (add 2435 (c210 s h eq) (add 809 (c69 s h eq) (add 812 (c72 s h eq) (add 2351 (c206 s h eq) (add 2387 (c208 s h eq) (add 971 (c106 s h eq) (add 992 (c115 s h eq) (add 848 (c76 s h eq) (add 989 (c112 s h eq) (add 851 (c79 s h eq) (add 893 (c92 s h eq) (add 875 (c86 s h eq) (add 899 (c505 s h eq) (add 1606 (c274 s h eq) (add 845 (c494 s h eq) (add 791 (c475 s h eq) (add 815 (c481 s h eq) (add 827 (c485 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c507 : Cut (present s) (2^517) (2^1738 ||| 2^1605 ||| 2^1557) := propagate (add 801 (c473 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 2349 (c204 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 1606 (c274 s h eq) (add 1737 (c492 s h eq) (add 843 (c479 s h eq) (add 897 (c480 s h eq) (add 896 (c502 s h eq) (add 803 (c506 s h eq) (add 813 (c247 s h eq) (add 825 (c289 s h eq) (add 894 (c367 s h eq) (add 789 (c3 s h) (add 1581 (c392 s h eq) (add 1599 (c404 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c508 : Cut (present s) (2^803 ||| 2^1557) 0 := propagate (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 897 (c213 s h eq) (add 843 (c212 s h eq) (add 813 (c247 s h eq) (add 825 (c289 s h eq) (add 894 (c367 s h eq) (add 789 (c219 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c509 : Cut (present s) (2^517) (2^1738 ||| 2^1605) := propagate (add 2435 (c210 s h eq) (add 809 (c69 s h eq) (add 812 (c72 s h eq) (add 2351 (c206 s h eq) (add 2387 (c208 s h eq) (add 971 (c106 s h eq) (add 992 (c115 s h eq) (add 848 (c76 s h eq) (add 989 (c112 s h eq) (add 851 (c79 s h eq) (add 893 (c92 s h eq) (add 875 (c86 s h eq) (add 1606 (c274 s h eq) (add 845 (c494 s h eq) (add 899 (c505 s h eq) (add 1557 (c507 s h eq) (add 803 (c508 s h eq) (add 791 (c475 s h eq) (add 815 (c481 s h eq) (add 827 (c485 s h eq) (add 896 (c504 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c510 : Cut (present s) (2^517) (2^1738) := propagate (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 2350 (c205 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 2374 (c207 s h eq) (add 2518 (c211 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 2422 (c209 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 2435 (c210 s h eq) (add 809 (c69 s h eq) (add 812 (c72 s h eq) (add 2351 (c206 s h eq) (add 2387 (c208 s h eq) (add 971 (c106 s h eq) (add 992 (c115 s h eq) (add 848 (c76 s h eq) (add 989 (c112 s h eq) (add 851 (c79 s h eq) (add 893 (c92 s h eq) (add 875 (c86 s h eq) (add 1606 (c274 s h eq) (add 1605 (c509 s h eq) (add 1582 (c419 s h eq) (add 1600 (c420 s h eq) (add 789 (c422 s h eq) (add 825 (c423 s h eq) (add 843 (c424 s h eq) (add 894 (c425 s h eq) (add 897 (c426 s h eq) (add 791 (c427 s h eq) (add 827 (c430 s h eq) (add 896 (c432 s h eq) (add 813 (c3 s h) (add 1651 (c245 s h eq) (add 803 (c247 s h eq) (add 815 (c248 s h eq) (add 845 (c486 s h eq) (add 1558 (c7 s h) (add 899 (c5 s h) (add 0 (c297 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c511 : Cut (present s) (2^1605) (2^1738 ||| 2^896) := propagate (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 2350 (c205 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 2374 (c207 s h eq) (add 2518 (c211 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 2422 (c209 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 2435 (c210 s h eq) (add 809 (c69 s h eq) (add 812 (c72 s h eq) (add 2351 (c206 s h eq) (add 2387 (c208 s h eq) (add 971 (c106 s h eq) (add 992 (c115 s h eq) (add 848 (c76 s h eq) (add 989 (c112 s h eq) (add 851 (c79 s h eq) (add 893 (c92 s h eq) (add 875 (c86 s h eq) (add 1582 (c419 s h eq) (add 1600 (c420 s h eq) (add 1606 (c421 s h eq) (add 789 (c422 s h eq) (add 825 (c423 s h eq) (add 843 (c424 s h eq) (add 894 (c425 s h eq) (add 897 (c426 s h eq) (add 791 (c427 s h eq) (add 827 (c430 s h eq) (add 813 (c3 s h) (add 1651 (c245 s h eq) (add 803 (c247 s h eq) (add 815 (c248 s h eq) (add 845 (c486 s h eq) (add 1558 (c7 s h) (add 899 (c5 s h) (add 0 (c297 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c512 : Cut (present s) (2^813 ||| 2^899) (2^1738 ||| 2^1606 ||| 2^1605) := propagate (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 2350 (c205 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 2374 (c207 s h eq) (add 2518 (c211 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 2422 (c209 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 2349 (c204 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 1558 (c297 s h eq) (add 1557 (c226 s h eq) (add 1737 (c492 s h eq) (add 1582 (c244 s h eq) (add 1651 (c245 s h eq) (add 1581 (c393 s h eq) (add 1600 (c7 s h) (add 1599 (c6 s h) (add 0 (c402 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c513 : Cut (present s) (2^1600) (2^1737 ||| 2^1605 ||| 2^1557) := propagate (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 2349 (c204 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 1581 (c389 s h eq) (add 1599 (c402 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c514 : Cut (present s) (2^1582) (2^897 ||| 2^894 ||| 2^843 ||| 2^813) := propagate (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 789 (c215 s h eq) (add 825 (c287 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c515 : Cut (present s) (2^899) (2^1738 ||| 2^1606 ||| 2^1605 ||| 2^547) := propagate (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 2350 (c205 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 2374 (c207 s h eq) (add 2518 (c211 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 2422 (c209 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 451 (c13 s h eq) (add 553 (c37 s h eq) (add 685 (c56 s h eq) (add 721 (c63 s h eq) (add 496 (c25 s h eq) (add 565 (c40 s h eq) (add 733 (c67 s h eq) (add 532 (c30 s h eq) (add 469 (c19 s h eq) (add 535 (c32 s h eq) (add 637 (c48 s h eq) (add 1737 (c492 s h eq) (add 517 (c510 s h eq) (add 1557 (c226 s h eq) (add 1558 (c297 s h eq) (add 894 (c378 s h eq) (add 448 (c416 s h eq) (add 449 (c417 s h eq) (add 843 (c479 s h eq) (add 897 (c480 s h eq) (add 541 (c457 s h eq) (add 813 (c512 s h eq) (add 1600 (c513 s h eq) (add 1582 (c514 s h eq) (add 1651 (c7 s h) (add 789 (c217 s h eq) (add 499 (c316 s h eq) (add 825 (c3 s h) (add 544 (c1 s h) (add 522 (c327 s h eq) (add 534 (c363 s h eq) (add 554 (c463 s h eq) (add 0 (c458 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c516 : Cut (present s) (2^1651) (2^1737 ||| 2^1605 ||| 2^1557 ||| 2^825) := propagate (add 801 (c473 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 2349 (c204 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 813 (c245 s h eq) (add 789 (c217 s h eq) (add 843 (c479 s h eq) (add 897 (c480 s h eq) (add 894 (c3 s h) (add 1581 (c396 s h eq) (add 1599 (c407 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c517 : Cut (present s) (2^827 ||| 2^1651) (2^1738 ||| 2^1606 ||| 2^1605 ||| 2^803 ||| 2^547) := propagate (add 451 (c13 s h eq) (add 553 (c37 s h eq) (add 685 (c56 s h eq) (add 721 (c63 s h eq) (add 496 (c25 s h eq) (add 565 (c40 s h eq) (add 733 (c67 s h eq) (add 532 (c30 s h eq) (add 469 (c19 s h eq) (add 535 (c32 s h eq) (add 637 (c48 s h eq) (add 534 (c381 s h eq) (add 825 (c290 s h eq) (add 844 (c262 s h eq) (add 838 (c261 s h eq) (add 808 (c260 s h eq) (add 802 (c259 s h eq) (add 826 (c257 s h eq) (add 1737 (c492 s h eq) (add 517 (c510 s h eq) (add 813 (c245 s h eq) (add 499 (c316 s h eq) (add 790 (c320 s h eq) (add 814 (c322 s h eq) (add 1557 (c516 s h eq) (add 894 (c483 s h eq) (add 832 (c493 s h eq) (add 448 (c379 s h eq) (add 449 (c380 s h eq) (add 541 (c457 s h eq) (add 544 (c1 s h) (add 554 (c463 s h eq) (add 522 (c351 s h eq) (add 0 (c458 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c518 : Cut (present s) (2^827 ||| 2^1557) (2^1738 ||| 2^1651 ||| 2^1606 ||| 2^813 ||| 2^803) := propagate (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 2350 (c205 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 2374 (c207 s h eq) (add 2518 (c211 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 2422 (c209 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 894 (c483 s h eq) (add 1558 (c465 s h eq) (add 1582 (c364 s h eq) (add 1600 (c365 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c519 : Cut (present s) (2^813 ||| 2^827) 0 := propagate (add 901 (c93 s h eq) (add 904 (c94 s h eq) (add 1033 (c123 s h eq) (add 907 (c95 s h eq) (add 1036 (c124 s h eq) (add 910 (c96 s h eq) (add 1039 (c125 s h eq) (add 916 (c97 s h eq) (add 919 (c98 s h eq) (add 922 (c99 s h eq) (add 1060 (c126 s h eq) (add 1063 (c127 s h eq) (add 937 (c100 s h eq) (add 1066 (c128 s h eq) (add 811 (c71 s h eq) (add 940 (c101 s h eq) (add 2350 (c205 s h eq) (add 943 (c102 s h eq) (add 946 (c103 s h eq) (add 1081 (c129 s h eq) (add 1084 (c130 s h eq) (add 1087 (c131 s h eq) (add 835 (c73 s h eq) (add 2374 (c207 s h eq) (add 970 (c105 s h eq) (add 2518 (c211 s h eq) (add 847 (c75 s h eq) (add 976 (c107 s h eq) (add 850 (c78 s h eq) (add 979 (c108 s h eq) (add 2422 (c209 s h eq) (add 853 (c80 s h eq) (add 982 (c109 s h eq) (add 856 (c81 s h eq) (add 859 (c82 s h eq) (add 988 (c111 s h eq) (add 862 (c83 s h eq) (add 991 (c114 s h eq) (add 997 (c117 s h eq) (add 1000 (c118 s h eq) (add 874 (c85 s h eq) (add 1003 (c119 s h eq) (add 880 (c87 s h eq) (add 883 (c88 s h eq) (add 1012 (c120 s h eq) (add 1018 (c122 s h eq) (add 886 (c89 s h eq) (add 1015 (c121 s h eq) (add 892 (c91 s h eq) (add 844 (c262 s h eq) (add 838 (c261 s h eq) (add 808 (c260 s h eq) (add 802 (c259 s h eq) (add 826 (c257 s h eq) (add 790 (c249 s h eq) (add 814 (c252 s h eq) (add 832 (c253 s h eq) (add 895 (c263 s h eq) (add 898 (c264 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c520 : Cut (present s) (2^789) (2^1737 ||| 2^1605 ||| 2^1557) := propagate (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 2349 (c204 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 1581 (c392 s h eq) (add 1599 (c404 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c521 : Cut (present s) 0 (2^1738 ||| 2^1606 ||| 2^896 ||| 2^803 ||| 2^547) := propagate (add 2435 (c210 s h eq) (add 809 (c69 s h eq) (add 812 (c72 s h eq) (add 2351 (c206 s h eq) (add 2387 (c208 s h eq) (add 971 (c106 s h eq) (add 992 (c115 s h eq) (add 848 (c76 s h eq) (add 989 (c112 s h eq) (add 851 (c79 s h eq) (add 893 (c92 s h eq) (add 875 (c86 s h eq) (add 801 (c473 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 2349 (c204 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 1605 (c511 s h eq) (add 1737 (c492 s h eq) (add 845 (c494 s h eq) (add 791 (c475 s h eq) (add 815 (c481 s h eq) (add 899 (c515 s h eq) (add 827 (c5 s h) (add 825 (c290 s h eq) (add 1651 (c517 s h eq) (add 813 (c519 s h eq) (add 1557 (c518 s h eq) (add 843 (c479 s h eq) (add 897 (c480 s h eq) (add 789 (c520 s h eq) (add 894 (c3 s h) (add 1581 (c396 s h eq) (add 1599 (c407 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c522 : Cut (present s) (2^1606 ||| 2^1737) 0 := propagate (add 1793 (c190 s h eq) (add 1796 (c191 s h eq) (add 1670 (c164 s h eq) (add 1799 (c192 s h eq) (add 1673 (c165 s h eq) (add 1676 (c166 s h eq) (add 1685 (c167 s h eq) (add 1688 (c168 s h eq) (add 1691 (c169 s h eq) (add 1694 (c170 s h eq) (add 2081 (c202 s h eq) (add 1697 (c171 s h eq) (add 2084 (c203 s h eq) (add 1571 (c134 s h eq) (add 1700 (c172 s h eq) (add 1829 (c193 s h eq) (add 1703 (c173 s h eq) (add 1832 (c194 s h eq) (add 1835 (c195 s h eq) (add 1580 (c139 s h eq) (add 2351 (c206 s h eq) (add 1838 (c196 s h eq) (add 1841 (c197 s h eq) (add 1844 (c198 s h eq) (add 1847 (c199 s h eq) (add 1595 (c142 s h eq) (add 1604 (c145 s h eq) (add 1781 (c472 s h eq) (add 1613 (c146 s h eq) (add 1616 (c147 s h eq) (add 1745 (c176 s h eq) (add 2387 (c208 s h eq) (add 1619 (c148 s h eq) (add 1748 (c179 s h eq) (add 1622 (c149 s h eq) (add 1751 (c182 s h eq) (add 1625 (c150 s h eq) (add 1628 (c151 s h eq) (add 2435 (c210 s h eq) (add 1631 (c152 s h eq) (add 1760 (c183 s h eq) (add 1766 (c184 s h eq) (add 1769 (c185 s h eq) (add 1643 (c155 s h eq) (add 1772 (c186 s h eq) (add 1649 (c158 s h eq) (add 1790 (c189 s h eq) (add 1787 (c188 s h eq) (add 1655 (c162 s h eq) (add 1784 (c187 s h eq) (add 1661 (c163 s h eq) (add 1679 (c286 s h eq) (add 1667 (c285 s h eq) (add 1664 (c284 s h eq) (add 1652 (c283 s h eq) (add 1607 (c282 s h eq) (add 1601 (c281 s h eq) (add 1583 (c280 s h eq) (add 1577 (c442 s h eq) (add 1739 (c450 s h eq) (add 1757 (c451 s h eq) (add 1559 (c453 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c523 : Cut (present s) 0 (2^1738 ||| 2^896 ||| 2^803 ||| 2^547) := propagate (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 2435 (c210 s h eq) (add 809 (c69 s h eq) (add 812 (c72 s h eq) (add 2351 (c206 s h eq) (add 2387 (c208 s h eq) (add 971 (c106 s h eq) (add 992 (c115 s h eq) (add 848 (c76 s h eq) (add 989 (c112 s h eq) (add 851 (c79 s h eq) (add 893 (c92 s h eq) (add 875 (c86 s h eq) (add 1605 (c511 s h eq) (add 1606 (c521 s h eq) (add 789 (c216 s h eq) (add 791 (c276 s h eq) (add 827 (c277 s h eq) (add 899 (c279 s h eq) (add 825 (c288 s h eq) (add 894 (c366 s h eq) (add 1581 (c390 s h eq) (add 1599 (c403 s h eq) (add 1737 (c522 s h eq) (add 1557 (c6 s h) (add 843 (c212 s h eq) (add 897 (c213 s h eq) (add 845 (c491 s h eq) (add 813 (c3 s h) (add 815 (c5 s h) (add 0 (c248 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c524 : Cut (present s) 0 (2^1738 ||| 2^896 ||| 2^547) := propagate (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 1605 (c511 s h eq) (add 803 (c523 s h eq) (add 813 (c247 s h eq) (add 825 (c289 s h eq) (add 894 (c367 s h eq) (add 1737 (c438 s h eq) (add 1557 (c508 s h eq) (add 843 (c479 s h eq) (add 897 (c480 s h eq) (add 789 (c520 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c525 : Cut (present s) 0 (2^1738 ||| 2^1557 ||| 2^547) := propagate (add 901 (c93 s h eq) (add 904 (c94 s h eq) (add 1033 (c123 s h eq) (add 907 (c95 s h eq) (add 1036 (c124 s h eq) (add 910 (c96 s h eq) (add 1039 (c125 s h eq) (add 916 (c97 s h eq) (add 919 (c98 s h eq) (add 922 (c99 s h eq) (add 1060 (c126 s h eq) (add 1063 (c127 s h eq) (add 937 (c100 s h eq) (add 1066 (c128 s h eq) (add 811 (c71 s h eq) (add 940 (c101 s h eq) (add 943 (c102 s h eq) (add 946 (c103 s h eq) (add 1081 (c129 s h eq) (add 1084 (c130 s h eq) (add 1087 (c131 s h eq) (add 835 (c73 s h eq) (add 970 (c105 s h eq) (add 847 (c75 s h eq) (add 976 (c107 s h eq) (add 850 (c78 s h eq) (add 979 (c108 s h eq) (add 853 (c80 s h eq) (add 982 (c109 s h eq) (add 856 (c81 s h eq) (add 859 (c82 s h eq) (add 988 (c111 s h eq) (add 862 (c83 s h eq) (add 991 (c114 s h eq) (add 997 (c117 s h eq) (add 1000 (c118 s h eq) (add 874 (c85 s h eq) (add 1003 (c119 s h eq) (add 880 (c87 s h eq) (add 883 (c88 s h eq) (add 1012 (c120 s h eq) (add 1018 (c122 s h eq) (add 886 (c89 s h eq) (add 1015 (c121 s h eq) (add 892 (c91 s h eq) (add 801 (c473 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 2349 (c204 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 2350 (c205 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 2374 (c207 s h eq) (add 2518 (c211 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 2422 (c209 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 451 (c13 s h eq) (add 553 (c37 s h eq) (add 685 (c56 s h eq) (add 721 (c63 s h eq) (add 496 (c25 s h eq) (add 565 (c40 s h eq) (add 733 (c67 s h eq) (add 532 (c30 s h eq) (add 469 (c19 s h eq) (add 535 (c32 s h eq) (add 637 (c48 s h eq) (add 896 (c524 s h eq) (add 1606 (c278 s h eq) (add 1737 (c492 s h eq) (add 1605 (c432 s h eq) (add 894 (c369 s h eq) (add 898 (c233 s h eq) (add 895 (c232 s h eq) (add 802 (c230 s h eq) (add 517 (c510 s h eq) (add 789 (c520 s h eq) (add 843 (c479 s h eq) (add 897 (c480 s h eq) (add 1600 (c513 s h eq) (add 838 (c499 s h eq) (add 844 (c501 s h eq) (add 808 (c503 s h eq) (add 790 (c495 s h eq) (add 814 (c496 s h eq) (add 826 (c497 s h eq) (add 832 (c4 s h) (add 813 (c253 s h eq) (add 825 (c3 s h) (add 1582 (c514 s h eq) (add 1581 (c394 s h eq) (add 1599 (c6 s h) (add 448 (c410 s h eq) (add 1558 (c412 s h eq) (add 541 (c414 s h eq) (add 544 (c415 s h eq) (add 1651 (c7 s h) (add 499 (c1 s h) (add 0 (c316 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c526 : Cut (present s) 0 (2^1738 ||| 2^547) := propagate (add 901 (c93 s h eq) (add 904 (c94 s h eq) (add 1033 (c123 s h eq) (add 907 (c95 s h eq) (add 1036 (c124 s h eq) (add 910 (c96 s h eq) (add 1039 (c125 s h eq) (add 916 (c97 s h eq) (add 919 (c98 s h eq) (add 922 (c99 s h eq) (add 1060 (c126 s h eq) (add 1063 (c127 s h eq) (add 937 (c100 s h eq) (add 1066 (c128 s h eq) (add 811 (c71 s h eq) (add 940 (c101 s h eq) (add 943 (c102 s h eq) (add 946 (c103 s h eq) (add 1081 (c129 s h eq) (add 1084 (c130 s h eq) (add 1087 (c131 s h eq) (add 835 (c73 s h eq) (add 970 (c105 s h eq) (add 847 (c75 s h eq) (add 976 (c107 s h eq) (add 850 (c78 s h eq) (add 979 (c108 s h eq) (add 853 (c80 s h eq) (add 982 (c109 s h eq) (add 856 (c81 s h eq) (add 859 (c82 s h eq) (add 988 (c111 s h eq) (add 862 (c83 s h eq) (add 991 (c114 s h eq) (add 997 (c117 s h eq) (add 1000 (c118 s h eq) (add 874 (c85 s h eq) (add 1003 (c119 s h eq) (add 880 (c87 s h eq) (add 883 (c88 s h eq) (add 1012 (c120 s h eq) (add 1018 (c122 s h eq) (add 886 (c89 s h eq) (add 1015 (c121 s h eq) (add 892 (c91 s h eq) (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 1570 (c133 s h eq) (add 1576 (c136 s h eq) (add 1579 (c138 s h eq) (add 2350 (c205 s h eq) (add 1594 (c141 s h eq) (add 1603 (c144 s h eq) (add 2374 (c207 s h eq) (add 2518 (c211 s h eq) (add 1744 (c175 s h eq) (add 1747 (c178 s h eq) (add 2422 (c209 s h eq) (add 1750 (c181 s h eq) (add 1642 (c154 s h eq) (add 1648 (c157 s h eq) (add 1654 (c161 s h eq) (add 451 (c13 s h eq) (add 553 (c37 s h eq) (add 685 (c56 s h eq) (add 721 (c63 s h eq) (add 496 (c25 s h eq) (add 565 (c40 s h eq) (add 733 (c67 s h eq) (add 532 (c30 s h eq) (add 469 (c19 s h eq) (add 535 (c32 s h eq) (add 637 (c48 s h eq) (add 517 (c510 s h eq) (add 896 (c524 s h eq) (add 802 (c230 s h eq) (add 895 (c232 s h eq) (add 898 (c233 s h eq) (add 1606 (c278 s h eq) (add 894 (c369 s h eq) (add 1557 (c525 s h eq) (add 843 (c212 s h eq) (add 897 (c213 s h eq) (add 803 (c508 s h eq) (add 838 (c499 s h eq) (add 844 (c501 s h eq) (add 808 (c503 s h eq) (add 790 (c495 s h eq) (add 814 (c496 s h eq) (add 826 (c497 s h eq) (add 832 (c4 s h) (add 789 (c227 s h eq) (add 813 (c253 s h eq) (add 1558 (c465 s h eq) (add 825 (c3 s h) (add 1582 (c514 s h eq) (add 522 (c327 s h eq) (add 534 (c363 s h eq) (add 448 (c324 s h eq) (add 449 (c326 s h eq) (add 1600 (c307 s h eq) (add 541 (c457 s h eq) (add 1651 (c7 s h) (add 499 (c316 s h eq) (add 544 (c1 s h) (add 554 (c463 s h eq) (add 0 (c458 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c527 : Cut (present s) (2^896 ||| 2^1557) (2^1738) := propagate (add 901 (c93 s h eq) (add 904 (c94 s h eq) (add 1033 (c123 s h eq) (add 907 (c95 s h eq) (add 1036 (c124 s h eq) (add 910 (c96 s h eq) (add 1039 (c125 s h eq) (add 916 (c97 s h eq) (add 919 (c98 s h eq) (add 922 (c99 s h eq) (add 1060 (c126 s h eq) (add 1063 (c127 s h eq) (add 937 (c100 s h eq) (add 1066 (c128 s h eq) (add 811 (c71 s h eq) (add 940 (c101 s h eq) (add 2350 (c205 s h eq) (add 943 (c102 s h eq) (add 946 (c103 s h eq) (add 1081 (c129 s h eq) (add 1084 (c130 s h eq) (add 1087 (c131 s h eq) (add 835 (c73 s h eq) (add 2374 (c207 s h eq) (add 970 (c105 s h eq) (add 2518 (c211 s h eq) (add 847 (c75 s h eq) (add 976 (c107 s h eq) (add 850 (c78 s h eq) (add 979 (c108 s h eq) (add 2422 (c209 s h eq) (add 853 (c80 s h eq) (add 982 (c109 s h eq) (add 856 (c81 s h eq) (add 859 (c82 s h eq) (add 988 (c111 s h eq) (add 862 (c83 s h eq) (add 991 (c114 s h eq) (add 997 (c117 s h eq) (add 1000 (c118 s h eq) (add 874 (c85 s h eq) (add 1003 (c119 s h eq) (add 880 (c87 s h eq) (add 883 (c88 s h eq) (add 1012 (c120 s h eq) (add 1018 (c122 s h eq) (add 886 (c89 s h eq) (add 1015 (c121 s h eq) (add 892 (c91 s h eq) (add 897 (c213 s h eq) (add 843 (c212 s h eq) (add 547 (c526 s h eq) (add 832 (c325 s h eq) (add 1606 (c275 s h eq) (add 826 (c256 s h eq) (add 802 (c230 s h eq) (add 895 (c232 s h eq) (add 898 (c233 s h eq) (add 894 (c369 s h eq) (add 790 (c495 s h eq) (add 814 (c496 s h eq) (add 838 (c499 s h eq) (add 844 (c501 s h eq) (add 808 (c503 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c528 : Cut (present s) (2^1557) (2^1738) := propagate (add 2435 (c210 s h eq) (add 809 (c69 s h eq) (add 812 (c72 s h eq) (add 2351 (c206 s h eq) (add 2387 (c208 s h eq) (add 971 (c106 s h eq) (add 992 (c115 s h eq) (add 848 (c76 s h eq) (add 989 (c112 s h eq) (add 851 (c79 s h eq) (add 893 (c92 s h eq) (add 875 (c86 s h eq) (add 547 (c526 s h eq) (add 1651 (c317 s h eq) (add 1606 (c275 s h eq) (add 845 (c265 s h eq) (add 899 (c226 s h eq) (add 803 (c508 s h eq) (add 815 (c477 s h eq) (add 896 (c527 s h eq) (add 1605 (c511 s h eq) (add 791 (c475 s h eq) (add 827 (c5 s h) (add 813 (c519 s h eq) (add 0 (c518 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c529 : Cut (present s) 0 (2^1738 ||| 2^1605) := propagate (add 1569 (c132 s h eq) (add 1575 (c135 s h eq) (add 1578 (c137 s h eq) (add 1593 (c140 s h eq) (add 1602 (c143 s h eq) (add 2037 (c201 s h eq) (add 1989 (c200 s h eq) (add 1749 (c180 s h eq) (add 1743 (c174 s h eq) (add 1746 (c177 s h eq) (add 1653 (c160 s h eq) (add 1641 (c153 s h eq) (add 1647 (c156 s h eq) (add 1650 (c159 s h eq) (add 801 (c473 s h eq) (add 2349 (c204 s h eq) (add 807 (c68 s h eq) (add 969 (c104 s h eq) (add 873 (c84 s h eq) (add 810 (c70 s h eq) (add 993 (c116 s h eq) (add 846 (c74 s h eq) (add 849 (c77 s h eq) (add 990 (c113 s h eq) (add 987 (c110 s h eq) (add 891 (c90 s h eq) (add 1557 (c528 s h eq) (add 547 (c526 s h eq) (add 1606 (c275 s h eq) (add 1737 (c492 s h eq) (add 1599 (c400 s h eq) (add 789 (c520 s h eq) (add 843 (c479 s h eq) (add 897 (c480 s h eq) (add 1581 (c6 s h) (add 813 (c393 s h eq) (add 825 (c394 s h eq) (add 894 (c396 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c530 : Cut (present s) 0 (2^1738) := propagate (add 1605 (c529 s h eq) (add 896 (c432 s h eq) (add 0 (c511 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c531 : Cut (present s) (2^448) 0 := propagate (add 1738 (c530 s h eq) (add 0 (c382 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c532 : Cut (present s) (2^547) 0 := propagate (add 1738 (c530 s h eq) (add 0 (c387 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c533 : Cut (present s) 0 0 := propagate (add 1738 (c530 s h eq) (add 547 (c532 s h eq) (add 448 (c531 s h eq) (add 0 (c455 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
theorem close : False := c533 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch9x80
