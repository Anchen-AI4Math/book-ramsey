module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch9x56
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 9) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 17248163904)
include s h in
private theorem c0 : Cut (present s) 0 15779788120757383844621291071348816036994248260700139777295192527853858839424596420812178051051903871893237115014106378950480204051156379788566522798819055524300045914365007432489913604819166404089455995326630369728409317445734637586573115589277401263480315585151501927677799831025329469354081065642373008635808742051928557905075175412631919860518058569035753414479641644694210400065571697342964674687648111437918425812143351116545693941689760997169231740067427606177164548133614964473669725971584497156501064306075967427967660512052979675536767722750099351264800242567912889922540296145076136587389919618316369920 := fullCut s h 0 0 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 45195254643857844452391522552056186625577606347100238851651090198334737047605512822775010547367720684817863232302911182932782907548852314508285640124427901619847928352274073680486718365629736091473054204894415921552031744 := fullCut s h 0 1 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 2498408715256455963624977390373183913343973118844897283770580842767227576992086737314007760941887115861260288993892444071539451475575328872069762173263475132772251941246198444041236465310213886999118204174630160877655253787432000560614603771752922319636443782582299732949876285459964572401158191351185161022351291158000794389700685931283829311109077293316218890693336582744868545244440152812206440353303154353233105317853927040348996269012152341066839540295580972013826714813733963978571044768883295709406265151298319937753194595039381758420146587525518068881548525877368488086223248461239824735412117431632466921044254467817472 := fullCut s h 0 2 (by decide +kernel)
include s h in
private theorem c3 : Cut (present s) 0 131661808029361064474122541992202249544316172470474290896938957889657411706431738059855987100606116738608709863898114516322696806682779725395040361126073989754846342223650752839934282507553095228819445591564242224229100999549808158043220482537489286899542806927109262299798576702052364647531326323060875437512721666750074735365806697524459192563914773873444570420147733289826848369892651509013842153766576752855030269846329644551510133269480221823134506565695331773597920815807191337697471770647548745556953520105366099346246695311361485017241865832713835991318514739586318160181882133632482158152100707208119821461367600977005901184369820794129080159199504493111894532035918488963787209156255670274503999488 := fullCut s h 1 0 (by decide +kernel)
include s h in
private theorem c4 : Cut (present s) 0 10186838987765750707754188332899868896534594010820570347334808676790870546506859877557660382939169741652985159170242601057920147554425464807391365520232400497144850268409267637610751994690196346874700281081845792809752087475582814007110906137563850442196504580101429234160994457098153801980628485908699059932222643480484167128746179065740503068240190226160825468516506988781920298141294872572150937741991182272861927573186775402274098181889696037472756370705198008016170119697457119109338202706265046566464457621478637509382659718211751786627190392643090452069423092731961300214824677829315406575564005406521038873790046590664821034036131255349729922537046910375290692712416572389530144009454819220276780066369498672668918142394695680 := fullCut s h 1 2 (by decide +kernel)
include s h in
private theorem c5 : Cut (present s) 0 131661808029361064474122541992202249544316172470474290896938957889657411706431738059855987100621896526729467247742735807394045622719773973655740500903369182282700201063075349260746496757744702557223539560238878943788777605243547517133491490249863081367485816316075004353758780298009296947450610509398675120787982325680672194292869173059050965025353837387839832379189032911252743597053915697949673816782326298261859265006729274213217034120042049446588865825168210288898541652614811056087406568983409097113231778859170089310330059118614777387484047318704512841436875308326567342664116121697026263523536489630775015428199168659410272636528989843672088965346111959357445180450935888767355552628058004100179034112 := fullCut s h 2 0 (by decide +kernel)
include s h in
private theorem c6 : Cut (present s) 0 98521061380535406738371357960340798550671679490072019840614393003574840954990572617487597269042883013256254278833738007996886158899600264931972355904199847965759265535618950366668985056050173183329079519440045546898027242240292814364379982115388109994034911141043078023389701604841241273511377816197992840846141199344151715760841625135931488687443298788331745410480359965930964669290905006019898672479302096576555813348912737650977423052216283550934897323544753077663507672410882050387342461218642769089890072777999720205690748781264395396629197217640046922840710918057480392349265974005319190590502967126906817502888240060430185583160445604818081509846575278809257474034546108547043098819329797541220238765217398837376015017668055968500959158842121978380288 := fullCut s h 2 1 (by decide +kernel)
include s h eq in
private theorem c7 : Cut (present s) (2^405) 0 := oneCut s h eq 405 5251 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^423) 0 := oneCut s h eq 423 5133 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^441) 0 := oneCut s h eq 441 5123 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^448) 0 := oneCut s h eq 448 5313 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^449) 0 := oneCut s h eq 449 5313 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^453) 0 := oneCut s h eq 453 5251 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^489) 0 := oneCut s h eq 489 4436 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^498) 0 := oneCut s h eq 498 5162 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^499) 0 := oneCut s h eq 499 5162 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^500) 0 := oneCut s h eq 500 5162 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^501) 0 := oneCut s h eq 501 5251 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^507) 0 := oneCut s h eq 507 4436 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^510) 0 := oneCut s h eq 510 4436 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^516) 0 := oneCut s h eq 516 1032 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^517) 0 := oneCut s h eq 517 1032 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^518) 0 := oneCut s h eq 518 1032 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^519) 0 := oneCut s h eq 519 1032 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^522) 0 := oneCut s h eq 522 1032 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^534) 0 := oneCut s h eq 534 1026 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^535) 0 := oneCut s h eq 535 1026 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^536) 0 := oneCut s h eq 536 1026 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^537) 0 := oneCut s h eq 537 1026 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^546) 0 := oneCut s h eq 546 1026 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^547) 0 := oneCut s h eq 547 1026 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^548) 0 := oneCut s h eq 548 1026 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^549) 0 := oneCut s h eq 549 1026 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^552) 0 := oneCut s h eq 552 5162 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^553) 0 := oneCut s h eq 553 5162 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^554) 0 := oneCut s h eq 554 5162 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^558) 0 := oneCut s h eq 558 4154 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^564) 0 := oneCut s h eq 564 4156 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^565) 0 := oneCut s h eq 565 4156 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^566) 0 := oneCut s h eq 566 4156 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^567) 0 := oneCut s h eq 567 4156 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^570) 0 := oneCut s h eq 570 4154 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^591) 0 := oneCut s h eq 591 4293 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^612) 0 := oneCut s h eq 612 5132 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^627) 0 := oneCut s h eq 627 80 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^630) 0 := oneCut s h eq 630 80 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^636) 0 := oneCut s h eq 636 80 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^637) 0 := oneCut s h eq 637 80 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^638) 0 := oneCut s h eq 638 80 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^639) 0 := oneCut s h eq 639 80 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^642) 0 := oneCut s h eq 642 80 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^648) 0 := oneCut s h eq 648 80 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^660) 0 := oneCut s h eq 660 80 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^675) 0 := oneCut s h eq 675 5185 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^684) 0 := oneCut s h eq 684 5444 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^686) 0 := oneCut s h eq 686 5444 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^687) 0 := oneCut s h eq 687 4293 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^696) 0 := oneCut s h eq 696 5672 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^708) 0 := oneCut s h eq 708 4204 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^720) 0 := oneCut s h eq 720 80 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^721) 0 := oneCut s h eq 721 80 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^722) 0 := oneCut s h eq 722 80 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^723) 0 := oneCut s h eq 723 80 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^726) 0 := oneCut s h eq 726 80 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^733) 0 := oneCut s h eq 733 80 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^807) 0 := oneCut s h eq 807 5388 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^809) 0 := oneCut s h eq 809 5388 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^810) 0 := oneCut s h eq 810 5164 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^812) 0 := oneCut s h eq 812 5164 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^825) 0 := oneCut s h eq 825 5394 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^827) 0 := oneCut s h eq 827 5394 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^846) 0 := oneCut s h eq 846 5170 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^848) 0 := oneCut s h eq 848 5170 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^894) 0 := oneCut s h eq 894 1056 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^896) 0 := oneCut s h eq 896 1056 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^897) 0 := oneCut s h eq 897 1056 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^899) 0 := oneCut s h eq 899 1056 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^969) 0 := oneCut s h eq 969 320 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^971) 0 := oneCut s h eq 971 320 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^987) 0 := oneCut s h eq 987 320 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^989) 0 := oneCut s h eq 989 320 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^990) 0 := oneCut s h eq 990 320 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^992) 0 := oneCut s h eq 992 320 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^993) 0 := oneCut s h eq 993 320 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^1569) 0 := oneCut s h eq 1569 4436 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^1570) 0 := oneCut s h eq 1570 4436 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 5644 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 5644 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5164 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5164 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 5650 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 5650 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^1599) 0 := oneCut s h eq 1599 5968 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 5650 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 5650 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^1605) 0 := oneCut s h eq 1605 5968 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^1641) 0 := oneCut s h eq 1641 4436 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^1642) 0 := oneCut s h eq 1642 4436 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 5162 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^1651) 0 := oneCut s h eq 1651 5162 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 5201 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 5201 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^1743) 0 := oneCut s h eq 1743 1088 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^1744) 0 := oneCut s h eq 1744 1088 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^1746) 0 := oneCut s h eq 1746 5204 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^1747) 0 := oneCut s h eq 1747 5204 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 1088 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 1088 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^1989) 0 := oneCut s h eq 1989 1088 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 5162 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^2081) 0 := oneCut s h eq 2081 4660 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^2084) 0 := oneCut s h eq 2084 4658 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^2349) 0 := oneCut s h eq 2349 768 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 768 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^2351) 0 := oneCut s h eq 2351 768 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 4436 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 768 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^2422) 0 := oneCut s h eq 2422 768 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^2435) 0 := oneCut s h eq 2435 4650 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^2518) 0 := oneCut s h eq 2518 320 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^1557 ||| 2^1606) 0 := pairCut s h eq 1606 1557 100670544 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^849 ||| 2^1557) 0 := pairCut s h eq 849 1557 201332048 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^497 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {497,1557,1558} {4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^496 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {496,1557,1558} {4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^789 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {789,1557,1558} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^891 ||| 2^1557) 0 := pairCut s h eq 891 1557 472388648 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^791 ||| 2^1557 ||| 2^1558) 0 := manyCut s h eq {791,1557,1558} {3,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^843 ||| 2^875) 0 := pairCut s h eq 875 843 83891234 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^497 ||| 2^1557 ||| 2^1582) 0 := manyCut s h eq {497,1557,1582} {4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^451 ||| 2^1582) 0 := pairCut s h eq 451 1582 67246632 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^496 ||| 2^1557 ||| 2^1582) 0 := manyCut s h eq {496,1557,1582} {4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^789 ||| 2^1582) 0 := pairCut s h eq 789 1582 201333288 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^801 ||| 2^1557 ||| 2^1582) 0 := manyCut s h eq {801,1557,1582} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^843 ||| 2^1582) 0 := pairCut s h eq 843 1582 134747472 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^873 ||| 2^1582) 0 := pairCut s h eq 873 1582 471996940 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^497 ||| 2^1600) 0 := pairCut s h eq 497 1600 344267344 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^496 ||| 2^1600) 0 := pairCut s h eq 496 1600 344267344 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^791 ||| 2^1600) 0 := pairCut s h eq 791 1600 357833296 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^451 ||| 2^452) 0 := pairCut s h eq 451 452 67245202 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^452 ||| 2^496) 0 := pairCut s h eq 496 452 75503634 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^452 ||| 2^541) 0 := pairCut s h eq 541 452 142613506 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^452 ||| 2^685) 0 := pairCut s h eq 685 452 75503634 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^426 ||| 2^452) 0 := pairCut s h eq 426 452 336469002 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^447 ||| 2^452) 0 := pairCut s h eq 447 452 142611521 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^450 ||| 2^452) 0 := pairCut s h eq 450 452 67246226 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^426 ||| 2^532) 0 := pairCut s h eq 426 532 75502602 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^447 ||| 2^532) 0 := pairCut s h eq 447 532 8454273 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^459 ||| 2^532) 0 := pairCut s h eq 459 532 8454273 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^462 ||| 2^532) 0 := pairCut s h eq 462 532 338826250 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^468 ||| 2^532) 0 := pairCut s h eq 468 532 142611468 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^471 ||| 2^532) 0 := pairCut s h eq 471 532 8454273 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^474 ||| 2^532) 0 := pairCut s h eq 474 532 75502602 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^495 ||| 2^532) 0 := pairCut s h eq 495 532 8454273 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^531 ||| 2^532) 0 := pairCut s h eq 531 532 3145776 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^532 ||| 2^540) 0 := pairCut s h eq 540 532 3145776 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^532 ||| 2^543) 0 := pairCut s h eq 543 532 3145776 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^532 ||| 2^555) 0 := pairCut s h eq 555 532 3145776 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^532 ||| 2^594) 0 := pairCut s h eq 594 532 75502916 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^452 ||| 2^678) 0 := pairCut s h eq 678 452 67247234 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^532 ||| 2^690) 0 := pairCut s h eq 690 532 75502916 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^451 ||| 2^470 ||| 2^1600) 0 := manyCut s h eq {451,470,1600} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^469 ||| 2^470) 0 := pairCut s h eq 469 470 67638412 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^470 ||| 2^532) 0 := pairCut s h eq 532 470 75502595 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^470 ||| 2^541) 0 := pairCut s h eq 541 470 142613514 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^470 ||| 2^815) 0 := pairCut s h eq 815 470 67378188 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^426 ||| 2^470) 0 := pairCut s h eq 426 470 67638412 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^447 ||| 2^470) 0 := pairCut s h eq 447 470 142611521 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^685 ||| 2^801) 0 := pairCut s h eq 801 685 276041844 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^685 ||| 2^843) 0 := pairCut s h eq 843 685 357832900 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^685 ||| 2^849) 0 := pairCut s h eq 849 685 343151890 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^685 ||| 2^873) 0 := pairCut s h eq 873 685 69212236 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^685 ||| 2^891) 0 := pairCut s h eq 891 685 69212356 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^497 ||| 2^1557 ||| 2^1648) 0 := manyCut s h eq {497,1557,1648} {4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^496 ||| 2^1648) 0 := pairCut s h eq 496 1648 344267784 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^791 ||| 2^1648) 0 := pairCut s h eq 791 1648 470096424 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^451 ||| 2^542) 0 := pairCut s h eq 542 451 142613506 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^450 ||| 2^451) 0 := pairCut s h eq 450 451 67246226 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^451 ||| 2^462) 0 := pairCut s h eq 462 451 67245202 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^451 ||| 2^471) 0 := pairCut s h eq 471 451 75502665 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^451 ||| 2^474) 0 := pairCut s h eq 474 451 67245206 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^451 ||| 2^495) 0 := pairCut s h eq 495 451 142612498 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^451 ||| 2^459 ||| 2^470) 0 := manyCut s h eq {451,459,470} {4} {0} 0 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^462 ||| 2^470) 0 := pairCut s h eq 462 470 337255434 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^468 ||| 2^470) 0 := pairCut s h eq 468 470 67639436 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^470 ||| 2^471) 0 := pairCut s h eq 471 470 67638413 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^470 ||| 2^474) 0 := pairCut s h eq 474 470 67638428 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^470 ||| 2^531) 0 := pairCut s h eq 531 470 142611459 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^470 ||| 2^540) 0 := pairCut s h eq 540 470 142613514 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^451 ||| 2^470 ||| 2^543) 0 := manyCut s h eq {451,470,543} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^451 ||| 2^555) 0 := pairCut s h eq 555 451 75503144 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^451 ||| 2^594) 0 := pairCut s h eq 594 451 341056642 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^470 ||| 2^678) 0 := pairCut s h eq 678 470 75502595 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^451 ||| 2^690) 0 := pairCut s h eq 690 451 67247234 (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^426 ||| 2^533) 0 := pairCut s h eq 426 533 75502602 (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^447 ||| 2^533) 0 := pairCut s h eq 447 533 8454273 (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^459 ||| 2^533) 0 := pairCut s h eq 459 533 8454273 (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^462 ||| 2^533) 0 := pairCut s h eq 462 533 338826250 (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) (2^468 ||| 2^533) 0 := pairCut s h eq 468 533 142611468 (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^471 ||| 2^533) 0 := pairCut s h eq 471 533 8454273 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^474 ||| 2^533) 0 := pairCut s h eq 474 533 75502602 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^495 ||| 2^533) 0 := pairCut s h eq 495 533 8454273 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^531 ||| 2^533) 0 := pairCut s h eq 531 533 3145776 (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^533 ||| 2^540) 0 := pairCut s h eq 540 533 3145776 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^533 ||| 2^543) 0 := pairCut s h eq 543 533 3145776 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^533 ||| 2^555) 0 := pairCut s h eq 555 533 3145776 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^533 ||| 2^594) 0 := pairCut s h eq 594 533 75502916 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^451 ||| 2^678) 0 := pairCut s h eq 678 451 67247234 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^533 ||| 2^690) 0 := pairCut s h eq 690 533 75502916 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^426 ||| 2^545) 0 := pairCut s h eq 426 545 338433034 (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^447 ||| 2^545) 0 := pairCut s h eq 447 545 274010197 (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^459 ||| 2^545) 0 := pairCut s h eq 459 545 8454273 (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^462 ||| 2^545) 0 := pairCut s h eq 462 545 338826250 (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^451 ||| 2^468 ||| 2^545) 0 := manyCut s h eq {451,468,545} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) (2^471 ||| 2^545) 0 := pairCut s h eq 471 545 274010197 (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^474 ||| 2^545) 0 := pairCut s h eq 474 545 338957322 (by decide +kernel)
include s h eq in
private theorem c215 : Cut (present s) (2^495 ||| 2^545) 0 := pairCut s h eq 495 545 8454273 (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^531 ||| 2^545) 0 := pairCut s h eq 531 545 3145776 (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^540 ||| 2^545) 0 := pairCut s h eq 540 545 3145776 (by decide +kernel)
include s h eq in
private theorem c218 : Cut (present s) (2^543 ||| 2^545) 0 := pairCut s h eq 543 545 3145776 (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) (2^545 ||| 2^555) 0 := pairCut s h eq 555 545 3145776 (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^545 ||| 2^594) 0 := pairCut s h eq 594 545 340071621 (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^545 ||| 2^690) 0 := pairCut s h eq 690 545 276041844 (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^469 ||| 2^533) 0 := pairCut s h eq 533 469 75502595 (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) (2^469 ||| 2^542) 0 := pairCut s h eq 542 469 142613514 (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) (2^426 ||| 2^469) 0 := pairCut s h eq 426 469 67638412 (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) (2^447 ||| 2^469) 0 := pairCut s h eq 447 469 142611521 (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^452 ||| 2^459 ||| 2^469) 0 := manyCut s h eq {452,459,469} {4} {0} 0 (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^452 ||| 2^462) 0 := pairCut s h eq 462 452 67245202 (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^468 ||| 2^469) 0 := pairCut s h eq 468 469 67639436 (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^452 ||| 2^471) 0 := pairCut s h eq 471 452 75502665 (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) (2^452 ||| 2^474) 0 := pairCut s h eq 474 452 67245206 (by decide +kernel)
include s h eq in
private theorem c231 : Cut (present s) (2^452 ||| 2^495) 0 := pairCut s h eq 495 452 142612498 (by decide +kernel)
include s h eq in
private theorem c232 : Cut (present s) (2^469 ||| 2^531) 0 := pairCut s h eq 531 469 142611459 (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^452 ||| 2^540) 0 := pairCut s h eq 540 452 142613506 (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) (2^452 ||| 2^469 ||| 2^543) 0 := manyCut s h eq {452,469,543} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^452 ||| 2^555) 0 := pairCut s h eq 555 452 75503144 (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) (2^452 ||| 2^594) 0 := pairCut s h eq 594 452 341056642 (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^452 ||| 2^690) 0 := pairCut s h eq 690 452 67247234 (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^450 ||| 2^469 ||| 2^545) 0 := manyCut s h eq {450,469,545} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) (2^469 ||| 2^678) 0 := pairCut s h eq 678 469 75502595 (by decide +kernel)
include s h eq in
private theorem c240 : Cut (present s) (2^497 ||| 2^532) 0 := pairCut s h eq 497 532 8454273 (by decide +kernel)
include s h eq in
private theorem c241 : Cut (present s) (2^532 ||| 2^533) 0 := pairCut s h eq 533 532 3145776 (by decide +kernel)
include s h eq in
private theorem c242 : Cut (present s) (2^532 ||| 2^542) 0 := pairCut s h eq 542 532 3145776 (by decide +kernel)
include s h eq in
private theorem c243 : Cut (present s) (2^532 ||| 2^545) 0 := pairCut s h eq 545 532 3145776 (by decide +kernel)
include s h eq in
private theorem c244 : Cut (present s) (2^497 ||| 2^685) 0 := pairCut s h eq 497 685 75503813 (by decide +kernel)
include s h eq in
private theorem c245 : Cut (present s) (2^533 ||| 2^685) 0 := pairCut s h eq 533 685 75502595 (by decide +kernel)
include s h eq in
private theorem c246 : Cut (present s) (2^542 ||| 2^685) 0 := pairCut s h eq 542 685 276041844 (by decide +kernel)
include s h eq in
private theorem c247 : Cut (present s) (2^545 ||| 2^685) 0 := pairCut s h eq 545 685 276041844 (by decide +kernel)
include s h eq in
private theorem c248 : Cut (present s) (2^685 ||| 2^803) 0 := pairCut s h eq 803 685 276041844 (by decide +kernel)
include s h eq in
private theorem c249 : Cut (present s) (2^685 ||| 2^845) 0 := pairCut s h eq 845 685 357832900 (by decide +kernel)
include s h eq in
private theorem c250 : Cut (present s) (2^685 ||| 2^851) 0 := pairCut s h eq 851 685 343151890 (by decide +kernel)
include s h eq in
private theorem c251 : Cut (present s) (2^685 ||| 2^875) 0 := pairCut s h eq 875 685 69212236 (by decide +kernel)
include s h eq in
private theorem c252 : Cut (present s) (2^685 ||| 2^893) 0 := pairCut s h eq 893 685 69212356 (by decide +kernel)
include s h eq in
private theorem c253 : Cut (present s) (2^497 ||| 2^1557 ||| 2^1654) 0 := manyCut s h eq {497,1557,1654} {4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c254 : Cut (present s) (2^451 ||| 2^1654) 0 := pairCut s h eq 451 1654 67246632 (by decide +kernel)
include s h eq in
private theorem c255 : Cut (present s) (2^496 ||| 2^1557 ||| 2^1654) 0 := manyCut s h eq {496,1557,1654} {4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c256 : Cut (present s) (2^873 ||| 2^1654) 0 := pairCut s h eq 873 1654 69213218 (by decide +kernel)
include s h eq in
private theorem c257 : Cut (present s) (2^791 ||| 2^1654) 0 := pairCut s h eq 791 1654 201333288 (by decide +kernel)
include s h eq in
private theorem c258 : Cut (present s) (2^801 ||| 2^803) 0 := pairCut s h eq 803 801 271847476 (by decide +kernel)
include s h eq in
private theorem c259 : Cut (present s) (2^801 ||| 2^815) 0 := pairCut s h eq 815 801 83893284 (by decide +kernel)
include s h eq in
private theorem c260 : Cut (present s) (2^791 ||| 2^813) 0 := pairCut s h eq 791 813 17039620 (by decide +kernel)
include s h eq in
private theorem c261 : Cut (present s) (2^1581 ||| 2^1582) 0 := pairCut s h eq 1582 1581 269422607 (by decide +kernel)
include s h eq in
private theorem c262 : Cut (present s) (2^1581 ||| 2^1654) 0 := pairCut s h eq 1654 1581 338302506 (by decide +kernel)
include s h eq in
private theorem c263 : Cut (present s) (2^789 ||| 2^1581) 0 := pairCut s h eq 789 1581 201333288 (by decide +kernel)
include s h eq in
private theorem c264 : Cut (present s) (2^813 ||| 2^1581) 0 := pairCut s h eq 813 1581 269422607 (by decide +kernel)
include s h eq in
private theorem c265 : Cut (present s) (2^843 ||| 2^1581) 0 := pairCut s h eq 843 1581 134747472 (by decide +kernel)
include s h eq in
private theorem c266 : Cut (present s) (2^849 ||| 2^1581) 0 := pairCut s h eq 849 1581 134747472 (by decide +kernel)
include s h eq in
private theorem c267 : Cut (present s) (2^873 ||| 2^1581) 0 := pairCut s h eq 873 1581 201333260 (by decide +kernel)
include s h eq in
private theorem c268 : Cut (present s) (2^891 ||| 2^1581) 0 := pairCut s h eq 891 1581 338435112 (by decide +kernel)
include s h eq in
private theorem c269 : Cut (present s) (2^791 ||| 2^1581) 0 := pairCut s h eq 791 1581 201333288 (by decide +kernel)
include s h eq in
private theorem c270 : Cut (present s) (2^801 ||| 2^1558 ||| 2^1581) 0 := manyCut s h eq {801,1558,1581} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c271 : Cut (present s) (2^845 ||| 2^1581) 0 := pairCut s h eq 845 1581 134747472 (by decide +kernel)
include s h eq in
private theorem c272 : Cut (present s) (2^801 ||| 2^851) 0 := pairCut s h eq 851 801 83893296 (by decide +kernel)
include s h eq in
private theorem c273 : Cut (present s) (2^801 ||| 2^875) 0 := pairCut s h eq 875 801 273944660 (by decide +kernel)
include s h eq in
private theorem c274 : Cut (present s) (2^801 ||| 2^893) 0 := pairCut s h eq 893 801 273944660 (by decide +kernel)
include s h eq in
private theorem c275 : Cut (present s) (2^1582 ||| 2^1647) 0 := pairCut s h eq 1582 1647 338433580 (by decide +kernel)
include s h eq in
private theorem c276 : Cut (present s) (2^1606 ||| 2^1647) 0 := pairCut s h eq 1606 1647 100668498 (by decide +kernel)
include s h eq in
private theorem c277 : Cut (present s) (2^1647 ||| 2^1648) 0 := pairCut s h eq 1648 1647 35652128 (by decide +kernel)
include s h eq in
private theorem c278 : Cut (present s) (2^1647 ||| 2^1654) 0 := pairCut s h eq 1654 1647 35652128 (by decide +kernel)
include s h eq in
private theorem c279 : Cut (present s) (2^791 ||| 2^1647) 0 := pairCut s h eq 791 1647 470096424 (by decide +kernel)
include s h eq in
private theorem c280 : Cut (present s) (2^426 ||| 2^1647) 0 := pairCut s h eq 426 1647 338433034 (by decide +kernel)
include s h eq in
private theorem c281 : Cut (present s) (2^447 ||| 2^1647) 0 := pairCut s h eq 447 1647 340073000 (by decide +kernel)
include s h eq in
private theorem c282 : Cut (present s) (2^497 ||| 2^1558 ||| 2^1647) 0 := manyCut s h eq {497,1558,1647} {4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c283 : Cut (present s) (2^496 ||| 2^1558 ||| 2^1647) 0 := manyCut s h eq {496,1558,1647} {4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c284 : Cut (present s) (2^541 ||| 2^1647) 0 := pairCut s h eq 541 1647 505680906 (by decide +kernel)
include s h eq in
private theorem c285 : Cut (present s) (2^462 ||| 2^469) 0 := pairCut s h eq 462 469 337255434 (by decide +kernel)
include s h eq in
private theorem c286 : Cut (present s) (2^469 ||| 2^471) 0 := pairCut s h eq 471 469 67638413 (by decide +kernel)
include s h eq in
private theorem c287 : Cut (present s) (2^469 ||| 2^474) 0 := pairCut s h eq 474 469 67638428 (by decide +kernel)
include s h eq in
private theorem c288 : Cut (present s) (2^469 ||| 2^540) 0 := pairCut s h eq 540 469 142613514 (by decide +kernel)
include s h eq in
private theorem c289 : Cut (present s) (2^543 ||| 2^1647) 0 := pairCut s h eq 543 1647 201333832 (by decide +kernel)
include s h eq in
private theorem c290 : Cut (present s) (2^459 ||| 2^544) 0 := pairCut s h eq 459 544 8454273 (by decide +kernel)
include s h eq in
private theorem c291 : Cut (present s) (2^452 ||| 2^468 ||| 2^544) 0 := manyCut s h eq {452,468,544} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c292 : Cut (present s) (2^495 ||| 2^544) 0 := pairCut s h eq 495 544 8454273 (by decide +kernel)
include s h eq in
private theorem c293 : Cut (present s) (2^531 ||| 2^544) 0 := pairCut s h eq 531 544 3145776 (by decide +kernel)
include s h eq in
private theorem c294 : Cut (present s) (2^543 ||| 2^544) 0 := pairCut s h eq 543 544 3145776 (by decide +kernel)
include s h eq in
private theorem c295 : Cut (present s) (2^544 ||| 2^555) 0 := pairCut s h eq 555 544 3145776 (by decide +kernel)
include s h eq in
private theorem c296 : Cut (present s) (2^544 ||| 2^594) 0 := pairCut s h eq 594 544 340071621 (by decide +kernel)
include s h eq in
private theorem c297 : Cut (present s) (2^544 ||| 2^690) 0 := pairCut s h eq 690 544 276041844 (by decide +kernel)
include s h eq in
private theorem c298 : Cut (present s) (2^495 ||| 2^1647) 0 := pairCut s h eq 495 1647 201333768 (by decide +kernel)
include s h eq in
private theorem c299 : Cut (present s) (2^555 ||| 2^1647) 0 := pairCut s h eq 555 1647 100671016 (by decide +kernel)
include s h eq in
private theorem c300 : Cut (present s) (2^594 ||| 2^1647) 0 := pairCut s h eq 594 1647 340073000 (by decide +kernel)
include s h eq in
private theorem c301 : Cut (present s) (2^451 ||| 2^540) 0 := pairCut s h eq 540 451 142613506 (by decide +kernel)
include s h eq in
private theorem c302 : Cut (present s) (2^450 ||| 2^470 ||| 2^544) 0 := manyCut s h eq {450,470,544} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c303 : Cut (present s) (2^496 ||| 2^533) 0 := pairCut s h eq 496 533 8454273 (by decide +kernel)
include s h eq in
private theorem c304 : Cut (present s) (2^533 ||| 2^541) 0 := pairCut s h eq 541 533 3145776 (by decide +kernel)
include s h eq in
private theorem c305 : Cut (present s) (2^533 ||| 2^544) 0 := pairCut s h eq 544 533 3145776 (by decide +kernel)
include s h eq in
private theorem c306 : Cut (present s) (2^496 ||| 2^542) 0 := pairCut s h eq 496 542 75506763 (by decide +kernel)
include s h eq in
private theorem c307 : Cut (present s) (2^541 ||| 2^542) 0 := pairCut s h eq 541 542 3145776 (by decide +kernel)
include s h eq in
private theorem c308 : Cut (present s) (2^542 ||| 2^544) 0 := pairCut s h eq 544 542 3145776 (by decide +kernel)
include s h eq in
private theorem c309 : Cut (present s) (2^496 ||| 2^545) 0 := pairCut s h eq 496 545 8454273 (by decide +kernel)
include s h eq in
private theorem c310 : Cut (present s) (2^541 ||| 2^545) 0 := pairCut s h eq 541 545 3145776 (by decide +kernel)
include s h eq in
private theorem c311 : Cut (present s) (2^544 ||| 2^545) 0 := pairCut s h eq 544 545 3145776 (by decide +kernel)
include s h eq in
private theorem c312 : Cut (present s) (2^1582 ||| 2^1653) 0 := pairCut s h eq 1582 1653 338433580 (by decide +kernel)
include s h eq in
private theorem c313 : Cut (present s) (2^1600 ||| 2^1653) 0 := pairCut s h eq 1600 1653 100669482 (by decide +kernel)
include s h eq in
private theorem c314 : Cut (present s) (2^1648 ||| 2^1653) 0 := pairCut s h eq 1648 1653 35652128 (by decide +kernel)
include s h eq in
private theorem c315 : Cut (present s) (2^1653 ||| 2^1654) 0 := pairCut s h eq 1654 1653 35652128 (by decide +kernel)
include s h eq in
private theorem c316 : Cut (present s) (2^451 ||| 2^1653) 0 := pairCut s h eq 451 1653 67246632 (by decide +kernel)
include s h eq in
private theorem c317 : Cut (present s) (2^791 ||| 2^1653) 0 := pairCut s h eq 791 1653 201333288 (by decide +kernel)
include s h eq in
private theorem c318 : Cut (present s) (2^497 ||| 2^1558 ||| 2^1653) 0 := manyCut s h eq {497,1558,1653} {4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c319 : Cut (present s) (2^496 ||| 2^1558 ||| 2^1653) 0 := manyCut s h eq {496,1558,1653} {4,6} {1} 1 (by decide +kernel)
include s h eq in
private theorem c320 : Cut (present s) (2^873 ||| 2^1653) 0 := pairCut s h eq 873 1653 69213218 (by decide +kernel)
include s h eq in
private theorem c321 : Cut (present s) (2^497 ||| 2^1606) 0 := pairCut s h eq 497 1606 344266834 (by decide +kernel)
include s h eq in
private theorem c322 : Cut (present s) (2^451 ||| 2^1606) 0 := pairCut s h eq 451 1606 67247122 (by decide +kernel)
include s h eq in
private theorem c323 : Cut (present s) (2^496 ||| 2^1606) 0 := pairCut s h eq 496 1606 344266834 (by decide +kernel)
include s h eq in
private theorem c324 : Cut (present s) (2^873 ||| 2^1606) 0 := pairCut s h eq 873 1606 338827348 (by decide +kernel)
include s h eq in
private theorem c325 : Cut (present s) (2^791 ||| 2^1606) 0 := pairCut s h eq 791 1606 357833296 (by decide +kernel)
include s h eq in
private theorem c326 : Cut (present s) (2^470 ||| 2^1600) (2^685 ||| 2^544 ||| 2^541 ||| 2^532 ||| 2^496) := propagate (add 448 (c10 s h eq) (add 547 (c30 s h eq) (add 517 (c21 s h eq) (add 553 (c34 s h eq) (add 721 (c60 s h eq) (add 565 (c38 s h eq) (add 499 (c15 s h eq) (add 733 (c64 s h eq) (add 535 (c26 s h eq) (add 637 (c47 s h eq) (add 469 (c161 s h eq) (add 451 (c160 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c327 : Cut (present s) (2^791 ||| 2^873) 0 := propagate (add 1570 (c85 s h eq) (add 1576 (c87 s h eq) (add 1579 (c89 s h eq) (add 2350 (c113 s h eq) (add 1594 (c91 s h eq) (add 1603 (c94 s h eq) (add 2374 (c115 s h eq) (add 1738 (c101 s h eq) (add 1744 (c103 s h eq) (add 1747 (c105 s h eq) (add 2518 (c119 s h eq) (add 1750 (c107 s h eq) (add 1642 (c97 s h eq) (add 2422 (c117 s h eq) (add 1651 (c99 s h eq) (add 1569 (c84 s h eq) (add 1575 (c86 s h eq) (add 1578 (c88 s h eq) (add 2349 (c112 s h eq) (add 1593 (c90 s h eq) (add 1599 (c92 s h eq) (add 1602 (c93 s h eq) (add 1605 (c95 s h eq) (add 1989 (c108 s h eq) (add 1737 (c100 s h eq) (add 1743 (c102 s h eq) (add 1746 (c104 s h eq) (add 1749 (c106 s h eq) (add 1641 (c96 s h eq) (add 2037 (c109 s h eq) (add 1650 (c98 s h eq) (add 1606 (c324 s h eq) (add 1653 (c320 s h eq) (add 1581 (c267 s h eq) (add 1654 (c256 s h eq) (add 1582 (c134 s h eq) (add 1600 (c137 s h eq) (add 1648 (c174 s h eq) (add 1647 (c279 s h eq) (add 1558 (c6 s h) (add 1557 (c5 s h) (add 0 (c126 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c328 : Cut (present s) (2^469) (2^545 ||| 2^497 ||| 2^452) := propagate (add 449 (c11 s h eq) (add 518 (c22 s h eq) (add 2081 (c110 s h eq) (add 548 (c31 s h eq) (add 554 (c35 s h eq) (add 686 (c55 s h eq) (add 722 (c61 s h eq) (add 566 (c39 s h eq) (add 500 (c16 s h eq) (add 536 (c27 s h eq) (add 2084 (c111 s h eq) (add 638 (c48 s h eq) (add 470 (c161 s h eq) (add 533 (c222 s h eq) (add 542 (c223 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c329 : Cut (present s) (2^451 ||| 2^533 ||| 2^1647) 0 := propagate (add 642 (c50 s h eq) (add 516 (c20 s h eq) (add 519 (c23 s h eq) (add 648 (c51 s h eq) (add 522 (c24 s h eq) (add 660 (c52 s h eq) (add 405 (c7 s h eq) (add 534 (c25 s h eq) (add 537 (c28 s h eq) (add 546 (c29 s h eq) (add 675 (c53 s h eq) (add 549 (c32 s h eq) (add 423 (c8 s h eq) (add 552 (c33 s h eq) (add 684 (c54 s h eq) (add 558 (c36 s h eq) (add 687 (c56 s h eq) (add 564 (c37 s h eq) (add 567 (c40 s h eq) (add 696 (c57 s h eq) (add 441 (c9 s h eq) (add 570 (c41 s h eq) (add 1989 (c108 s h eq) (add 708 (c58 s h eq) (add 453 (c12 s h eq) (add 591 (c42 s h eq) (add 720 (c59 s h eq) (add 723 (c62 s h eq) (add 726 (c63 s h eq) (add 2037 (c109 s h eq) (add 612 (c43 s h eq) (add 489 (c13 s h eq) (add 639 (c49 s h eq) (add 498 (c14 s h eq) (add 627 (c44 s h eq) (add 636 (c46 s h eq) (add 501 (c17 s h eq) (add 630 (c45 s h eq) (add 507 (c18 s h eq) (add 510 (c19 s h eq) (add 540 (c301 s h eq) (add 678 (c206 s h eq) (add 690 (c192 s h eq) (add 474 (c179 s h eq) (add 471 (c178 s h eq) (add 462 (c177 s h eq) (add 450 (c176 s h eq) (add 594 (c300 s h eq) (add 555 (c299 s h eq) (add 495 (c298 s h eq) (add 543 (c289 s h eq) (add 447 (c281 s h eq) (add 426 (c280 s h eq) (add 459 (c195 s h eq) (add 468 (c197 s h eq) (add 531 (c201 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c330 : Cut (present s) (2^451 ||| 2^1647) (2^545 ||| 2^497 ||| 2^452) := propagate (add 449 (c11 s h eq) (add 518 (c22 s h eq) (add 2081 (c110 s h eq) (add 548 (c31 s h eq) (add 554 (c35 s h eq) (add 686 (c55 s h eq) (add 722 (c61 s h eq) (add 566 (c39 s h eq) (add 500 (c16 s h eq) (add 536 (c27 s h eq) (add 2084 (c111 s h eq) (add 638 (c48 s h eq) (add 642 (c50 s h eq) (add 516 (c20 s h eq) (add 519 (c23 s h eq) (add 648 (c51 s h eq) (add 522 (c24 s h eq) (add 660 (c52 s h eq) (add 405 (c7 s h eq) (add 534 (c25 s h eq) (add 537 (c28 s h eq) (add 546 (c29 s h eq) (add 675 (c53 s h eq) (add 549 (c32 s h eq) (add 423 (c8 s h eq) (add 552 (c33 s h eq) (add 684 (c54 s h eq) (add 558 (c36 s h eq) (add 687 (c56 s h eq) (add 564 (c37 s h eq) (add 567 (c40 s h eq) (add 696 (c57 s h eq) (add 441 (c9 s h eq) (add 570 (c41 s h eq) (add 1989 (c108 s h eq) (add 708 (c58 s h eq) (add 453 (c12 s h eq) (add 591 (c42 s h eq) (add 720 (c59 s h eq) (add 723 (c62 s h eq) (add 726 (c63 s h eq) (add 2037 (c109 s h eq) (add 612 (c43 s h eq) (add 489 (c13 s h eq) (add 639 (c49 s h eq) (add 498 (c14 s h eq) (add 627 (c44 s h eq) (add 636 (c46 s h eq) (add 501 (c17 s h eq) (add 630 (c45 s h eq) (add 507 (c18 s h eq) (add 510 (c19 s h eq) (add 594 (c300 s h eq) (add 555 (c299 s h eq) (add 495 (c298 s h eq) (add 543 (c289 s h eq) (add 447 (c281 s h eq) (add 426 (c280 s h eq) (add 542 (c175 s h eq) (add 450 (c176 s h eq) (add 462 (c177 s h eq) (add 471 (c178 s h eq) (add 474 (c179 s h eq) (add 690 (c192 s h eq) (add 678 (c206 s h eq) (add 540 (c301 s h eq) (add 533 (c329 s h eq) (add 470 (c2 s h) (add 468 (c183 s h eq) (add 531 (c186 s h eq) (add 459 (c181 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c331 : Cut (present s) (2^532) 0 := propagate (add 449 (c11 s h eq) (add 518 (c22 s h eq) (add 2081 (c110 s h eq) (add 548 (c31 s h eq) (add 554 (c35 s h eq) (add 686 (c55 s h eq) (add 722 (c61 s h eq) (add 566 (c39 s h eq) (add 500 (c16 s h eq) (add 536 (c27 s h eq) (add 2084 (c111 s h eq) (add 638 (c48 s h eq) (add 642 (c50 s h eq) (add 516 (c20 s h eq) (add 519 (c23 s h eq) (add 648 (c51 s h eq) (add 522 (c24 s h eq) (add 660 (c52 s h eq) (add 405 (c7 s h eq) (add 534 (c25 s h eq) (add 537 (c28 s h eq) (add 546 (c29 s h eq) (add 675 (c53 s h eq) (add 549 (c32 s h eq) (add 423 (c8 s h eq) (add 552 (c33 s h eq) (add 684 (c54 s h eq) (add 558 (c36 s h eq) (add 687 (c56 s h eq) (add 564 (c37 s h eq) (add 567 (c40 s h eq) (add 696 (c57 s h eq) (add 441 (c9 s h eq) (add 570 (c41 s h eq) (add 1989 (c108 s h eq) (add 708 (c58 s h eq) (add 453 (c12 s h eq) (add 591 (c42 s h eq) (add 720 (c59 s h eq) (add 723 (c62 s h eq) (add 726 (c63 s h eq) (add 2037 (c109 s h eq) (add 612 (c43 s h eq) (add 489 (c13 s h eq) (add 639 (c49 s h eq) (add 498 (c14 s h eq) (add 627 (c44 s h eq) (add 636 (c46 s h eq) (add 501 (c17 s h eq) (add 630 (c45 s h eq) (add 507 (c18 s h eq) (add 510 (c19 s h eq) (add 426 (c145 s h eq) (add 447 (c146 s h eq) (add 459 (c147 s h eq) (add 462 (c148 s h eq) (add 468 (c149 s h eq) (add 471 (c150 s h eq) (add 474 (c151 s h eq) (add 495 (c152 s h eq) (add 531 (c153 s h eq) (add 540 (c154 s h eq) (add 543 (c155 s h eq) (add 555 (c156 s h eq) (add 594 (c157 s h eq) (add 690 (c159 s h eq) (add 470 (c162 s h eq) (add 497 (c240 s h eq) (add 533 (c241 s h eq) (add 542 (c242 s h eq) (add 545 (c243 s h eq) (add 452 (c2 s h) (add 450 (c144 s h eq) (add 678 (c158 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c332 : Cut (present s) (2^452 ||| 2^469 ||| 2^1647) 0 := propagate (add 642 (c50 s h eq) (add 516 (c20 s h eq) (add 519 (c23 s h eq) (add 648 (c51 s h eq) (add 522 (c24 s h eq) (add 660 (c52 s h eq) (add 405 (c7 s h eq) (add 534 (c25 s h eq) (add 537 (c28 s h eq) (add 546 (c29 s h eq) (add 675 (c53 s h eq) (add 549 (c32 s h eq) (add 423 (c8 s h eq) (add 552 (c33 s h eq) (add 684 (c54 s h eq) (add 558 (c36 s h eq) (add 687 (c56 s h eq) (add 564 (c37 s h eq) (add 567 (c40 s h eq) (add 696 (c57 s h eq) (add 441 (c9 s h eq) (add 570 (c41 s h eq) (add 1989 (c108 s h eq) (add 708 (c58 s h eq) (add 453 (c12 s h eq) (add 591 (c42 s h eq) (add 720 (c59 s h eq) (add 723 (c62 s h eq) (add 726 (c63 s h eq) (add 2037 (c109 s h eq) (add 612 (c43 s h eq) (add 489 (c13 s h eq) (add 639 (c49 s h eq) (add 498 (c14 s h eq) (add 627 (c44 s h eq) (add 636 (c46 s h eq) (add 501 (c17 s h eq) (add 630 (c45 s h eq) (add 507 (c18 s h eq) (add 510 (c19 s h eq) (add 690 (c237 s h eq) (add 540 (c233 s h eq) (add 474 (c230 s h eq) (add 471 (c229 s h eq) (add 462 (c227 s h eq) (add 678 (c158 s h eq) (add 450 (c144 s h eq) (add 594 (c300 s h eq) (add 555 (c299 s h eq) (add 495 (c298 s h eq) (add 543 (c289 s h eq) (add 447 (c281 s h eq) (add 426 (c280 s h eq) (add 468 (c228 s h eq) (add 531 (c232 s h eq) (add 459 (c226 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c333 : Cut (present s) (2^452 ||| 2^1647) 0 := propagate (add 448 (c10 s h eq) (add 547 (c30 s h eq) (add 517 (c21 s h eq) (add 553 (c34 s h eq) (add 721 (c60 s h eq) (add 565 (c38 s h eq) (add 499 (c15 s h eq) (add 532 (c331 s h eq) (add 733 (c64 s h eq) (add 535 (c26 s h eq) (add 637 (c47 s h eq) (add 642 (c50 s h eq) (add 516 (c20 s h eq) (add 519 (c23 s h eq) (add 648 (c51 s h eq) (add 522 (c24 s h eq) (add 660 (c52 s h eq) (add 405 (c7 s h eq) (add 534 (c25 s h eq) (add 537 (c28 s h eq) (add 546 (c29 s h eq) (add 675 (c53 s h eq) (add 549 (c32 s h eq) (add 423 (c8 s h eq) (add 552 (c33 s h eq) (add 684 (c54 s h eq) (add 558 (c36 s h eq) (add 687 (c56 s h eq) (add 564 (c37 s h eq) (add 567 (c40 s h eq) (add 696 (c57 s h eq) (add 441 (c9 s h eq) (add 570 (c41 s h eq) (add 1989 (c108 s h eq) (add 708 (c58 s h eq) (add 453 (c12 s h eq) (add 591 (c42 s h eq) (add 720 (c59 s h eq) (add 723 (c62 s h eq) (add 726 (c63 s h eq) (add 2037 (c109 s h eq) (add 612 (c43 s h eq) (add 489 (c13 s h eq) (add 639 (c49 s h eq) (add 498 (c14 s h eq) (add 627 (c44 s h eq) (add 636 (c46 s h eq) (add 501 (c17 s h eq) (add 630 (c45 s h eq) (add 507 (c18 s h eq) (add 510 (c19 s h eq) (add 594 (c300 s h eq) (add 555 (c299 s h eq) (add 495 (c298 s h eq) (add 543 (c289 s h eq) (add 541 (c284 s h eq) (add 447 (c281 s h eq) (add 426 (c280 s h eq) (add 451 (c138 s h eq) (add 496 (c139 s h eq) (add 685 (c141 s h eq) (add 450 (c144 s h eq) (add 678 (c158 s h eq) (add 462 (c227 s h eq) (add 471 (c229 s h eq) (add 474 (c230 s h eq) (add 540 (c233 s h eq) (add 690 (c237 s h eq) (add 469 (c332 s h eq) (add 544 (c1 s h) (add 459 (c290 s h eq) (add 468 (c291 s h eq) (add 531 (c293 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c334 : Cut (present s) (2^497 ||| 2^1647) 0 := propagate (add 1570 (c85 s h eq) (add 1576 (c87 s h eq) (add 1579 (c89 s h eq) (add 2350 (c113 s h eq) (add 1594 (c91 s h eq) (add 1603 (c94 s h eq) (add 2374 (c115 s h eq) (add 1738 (c101 s h eq) (add 1744 (c103 s h eq) (add 1747 (c105 s h eq) (add 2518 (c119 s h eq) (add 1750 (c107 s h eq) (add 1642 (c97 s h eq) (add 2422 (c117 s h eq) (add 1651 (c99 s h eq) (add 1654 (c278 s h eq) (add 1648 (c277 s h eq) (add 1606 (c276 s h eq) (add 1582 (c275 s h eq) (add 1600 (c135 s h eq) (add 1558 (c282 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c335 : Cut (present s) (2^533) (2^541 ||| 2^469 ||| 2^451) := propagate (add 448 (c10 s h eq) (add 547 (c30 s h eq) (add 517 (c21 s h eq) (add 553 (c34 s h eq) (add 721 (c60 s h eq) (add 565 (c38 s h eq) (add 499 (c15 s h eq) (add 532 (c331 s h eq) (add 733 (c64 s h eq) (add 535 (c26 s h eq) (add 637 (c47 s h eq) (add 685 (c245 s h eq) (add 496 (c303 s h eq) (add 544 (c305 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c336 : Cut (present s) (2^542) (2^541 ||| 2^469 ||| 2^451) := propagate (add 448 (c10 s h eq) (add 547 (c30 s h eq) (add 517 (c21 s h eq) (add 553 (c34 s h eq) (add 721 (c60 s h eq) (add 565 (c38 s h eq) (add 499 (c15 s h eq) (add 532 (c331 s h eq) (add 733 (c64 s h eq) (add 535 (c26 s h eq) (add 637 (c47 s h eq) (add 685 (c246 s h eq) (add 496 (c306 s h eq) (add 544 (c308 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c337 : Cut (present s) (2^496 ||| 2^1647) 0 := propagate (add 1570 (c85 s h eq) (add 1576 (c87 s h eq) (add 1579 (c89 s h eq) (add 2350 (c113 s h eq) (add 1594 (c91 s h eq) (add 1603 (c94 s h eq) (add 2374 (c115 s h eq) (add 1738 (c101 s h eq) (add 1744 (c103 s h eq) (add 1747 (c105 s h eq) (add 2518 (c119 s h eq) (add 1750 (c107 s h eq) (add 1642 (c97 s h eq) (add 2422 (c117 s h eq) (add 1651 (c99 s h eq) (add 1654 (c278 s h eq) (add 1648 (c277 s h eq) (add 1606 (c276 s h eq) (add 1582 (c275 s h eq) (add 1600 (c136 s h eq) (add 1558 (c283 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c338 : Cut (present s) (2^470 ||| 2^544) (2^594 ||| 2^555 ||| 2^543 ||| 2^495 ||| 2^447 ||| 2^426) := propagate (add 642 (c50 s h eq) (add 516 (c20 s h eq) (add 519 (c23 s h eq) (add 648 (c51 s h eq) (add 522 (c24 s h eq) (add 660 (c52 s h eq) (add 405 (c7 s h eq) (add 534 (c25 s h eq) (add 537 (c28 s h eq) (add 546 (c29 s h eq) (add 675 (c53 s h eq) (add 549 (c32 s h eq) (add 423 (c8 s h eq) (add 552 (c33 s h eq) (add 684 (c54 s h eq) (add 558 (c36 s h eq) (add 687 (c56 s h eq) (add 564 (c37 s h eq) (add 567 (c40 s h eq) (add 696 (c57 s h eq) (add 441 (c9 s h eq) (add 570 (c41 s h eq) (add 1989 (c108 s h eq) (add 708 (c58 s h eq) (add 453 (c12 s h eq) (add 591 (c42 s h eq) (add 720 (c59 s h eq) (add 723 (c62 s h eq) (add 726 (c63 s h eq) (add 2037 (c109 s h eq) (add 612 (c43 s h eq) (add 489 (c13 s h eq) (add 639 (c49 s h eq) (add 498 (c14 s h eq) (add 627 (c44 s h eq) (add 636 (c46 s h eq) (add 501 (c17 s h eq) (add 630 (c45 s h eq) (add 507 (c18 s h eq) (add 510 (c19 s h eq) (add 678 (c191 s h eq) (add 540 (c187 s h eq) (add 531 (c186 s h eq) (add 474 (c185 s h eq) (add 471 (c184 s h eq) (add 468 (c183 s h eq) (add 462 (c182 s h eq) (add 459 (c290 s h eq) (add 690 (c297 s h eq) (add 450 (c302 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c339 : Cut (present s) (2^1647) (2^545) := propagate (add 449 (c11 s h eq) (add 518 (c22 s h eq) (add 2081 (c110 s h eq) (add 548 (c31 s h eq) (add 554 (c35 s h eq) (add 686 (c55 s h eq) (add 722 (c61 s h eq) (add 566 (c39 s h eq) (add 500 (c16 s h eq) (add 536 (c27 s h eq) (add 2084 (c111 s h eq) (add 638 (c48 s h eq) (add 448 (c10 s h eq) (add 547 (c30 s h eq) (add 517 (c21 s h eq) (add 553 (c34 s h eq) (add 721 (c60 s h eq) (add 565 (c38 s h eq) (add 499 (c15 s h eq) (add 532 (c331 s h eq) (add 733 (c64 s h eq) (add 535 (c26 s h eq) (add 637 (c47 s h eq) (add 896 (c74 s h eq) (add 2435 (c118 s h eq) (add 809 (c66 s h eq) (add 812 (c68 s h eq) (add 2351 (c114 s h eq) (add 899 (c76 s h eq) (add 827 (c70 s h eq) (add 971 (c78 s h eq) (add 848 (c72 s h eq) (add 2387 (c116 s h eq) (add 989 (c80 s h eq) (add 992 (c82 s h eq) (add 791 (c279 s h eq) (add 426 (c280 s h eq) (add 447 (c281 s h eq) (add 541 (c284 s h eq) (add 543 (c289 s h eq) (add 495 (c298 s h eq) (add 555 (c299 s h eq) (add 594 (c300 s h eq) (add 452 (c333 s h eq) (add 497 (c334 s h eq) (add 469 (c328 s h eq) (add 451 (c330 s h eq) (add 533 (c335 s h eq) (add 542 (c336 s h eq) (add 470 (c2 s h) (add 815 (c164 s h eq) (add 496 (c337 s h eq) (add 544 (c338 s h eq) (add 685 (c1 s h) (add 803 (c248 s h eq) (add 845 (c249 s h eq) (add 851 (c250 s h eq) (add 875 (c251 s h eq) (add 893 (c252 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c340 : Cut (present s) (2^685) (2^545) := propagate (add 449 (c11 s h eq) (add 518 (c22 s h eq) (add 2081 (c110 s h eq) (add 548 (c31 s h eq) (add 554 (c35 s h eq) (add 686 (c55 s h eq) (add 722 (c61 s h eq) (add 566 (c39 s h eq) (add 500 (c16 s h eq) (add 536 (c27 s h eq) (add 2084 (c111 s h eq) (add 638 (c48 s h eq) (add 896 (c74 s h eq) (add 2435 (c118 s h eq) (add 809 (c66 s h eq) (add 812 (c68 s h eq) (add 2351 (c114 s h eq) (add 899 (c76 s h eq) (add 827 (c70 s h eq) (add 971 (c78 s h eq) (add 848 (c72 s h eq) (add 2387 (c116 s h eq) (add 989 (c80 s h eq) (add 992 (c82 s h eq) (add 897 (c75 s h eq) (add 807 (c65 s h eq) (add 969 (c77 s h eq) (add 810 (c67 s h eq) (add 993 (c83 s h eq) (add 846 (c71 s h eq) (add 990 (c81 s h eq) (add 825 (c69 s h eq) (add 987 (c79 s h eq) (add 894 (c73 s h eq) (add 1569 (c84 s h eq) (add 1575 (c86 s h eq) (add 1578 (c88 s h eq) (add 2349 (c112 s h eq) (add 1593 (c90 s h eq) (add 1599 (c92 s h eq) (add 1602 (c93 s h eq) (add 1605 (c95 s h eq) (add 1989 (c108 s h eq) (add 1737 (c100 s h eq) (add 1743 (c102 s h eq) (add 1746 (c104 s h eq) (add 1749 (c106 s h eq) (add 1641 (c96 s h eq) (add 2037 (c109 s h eq) (add 1650 (c98 s h eq) (add 1570 (c85 s h eq) (add 1576 (c87 s h eq) (add 1579 (c89 s h eq) (add 2350 (c113 s h eq) (add 1594 (c91 s h eq) (add 1603 (c94 s h eq) (add 2374 (c115 s h eq) (add 1738 (c101 s h eq) (add 1744 (c103 s h eq) (add 1747 (c105 s h eq) (add 2518 (c119 s h eq) (add 1750 (c107 s h eq) (add 1642 (c97 s h eq) (add 2422 (c117 s h eq) (add 1651 (c99 s h eq) (add 1647 (c339 s h eq) (add 452 (c141 s h eq) (add 801 (c167 s h eq) (add 843 (c168 s h eq) (add 849 (c169 s h eq) (add 873 (c170 s h eq) (add 891 (c171 s h eq) (add 497 (c244 s h eq) (add 533 (c245 s h eq) (add 542 (c246 s h eq) (add 803 (c248 s h eq) (add 845 (c249 s h eq) (add 851 (c250 s h eq) (add 875 (c251 s h eq) (add 893 (c252 s h eq) (add 470 (c2 s h) (add 815 (c164 s h eq) (add 791 (c4 s h) (add 1600 (c137 s h eq) (add 1648 (c174 s h eq) (add 1654 (c257 s h eq) (add 813 (c260 s h eq) (add 1581 (c269 s h eq) (add 1653 (c317 s h eq) (add 1606 (c325 s h eq) (add 789 (c3 s h) (add 1557 (c5 s h) (add 1582 (c131 s h eq) (add 1558 (c124 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c341 : Cut (present s) (2^791) (2^1647) := propagate (add 1569 (c84 s h eq) (add 1575 (c86 s h eq) (add 1578 (c88 s h eq) (add 1593 (c90 s h eq) (add 1599 (c92 s h eq) (add 1602 (c93 s h eq) (add 1605 (c95 s h eq) (add 1989 (c108 s h eq) (add 1737 (c100 s h eq) (add 1743 (c102 s h eq) (add 1746 (c104 s h eq) (add 1749 (c106 s h eq) (add 1641 (c96 s h eq) (add 2037 (c109 s h eq) (add 1650 (c98 s h eq) (add 1570 (c85 s h eq) (add 1576 (c87 s h eq) (add 1579 (c89 s h eq) (add 2350 (c113 s h eq) (add 1594 (c91 s h eq) (add 1603 (c94 s h eq) (add 2374 (c115 s h eq) (add 1738 (c101 s h eq) (add 1744 (c103 s h eq) (add 1747 (c105 s h eq) (add 2518 (c119 s h eq) (add 1750 (c107 s h eq) (add 1642 (c97 s h eq) (add 2422 (c117 s h eq) (add 1651 (c99 s h eq) (add 897 (c75 s h eq) (add 2349 (c112 s h eq) (add 807 (c65 s h eq) (add 969 (c77 s h eq) (add 810 (c67 s h eq) (add 993 (c83 s h eq) (add 846 (c71 s h eq) (add 990 (c81 s h eq) (add 825 (c69 s h eq) (add 987 (c79 s h eq) (add 894 (c73 s h eq) (add 1600 (c137 s h eq) (add 1648 (c174 s h eq) (add 1654 (c257 s h eq) (add 813 (c260 s h eq) (add 1581 (c269 s h eq) (add 1653 (c317 s h eq) (add 1606 (c325 s h eq) (add 873 (c327 s h eq) (add 1557 (c5 s h) (add 849 (c121 s h eq) (add 891 (c125 s h eq) (add 1558 (c126 s h eq) (add 1582 (c6 s h) (add 789 (c131 s h eq) (add 843 (c133 s h eq) (add 801 (c132 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c342 : Cut (present s) (2^1582) (2^545 ||| 2^544 ||| 2^541 ||| 2^469) := propagate (add 448 (c10 s h eq) (add 547 (c30 s h eq) (add 517 (c21 s h eq) (add 553 (c34 s h eq) (add 721 (c60 s h eq) (add 565 (c38 s h eq) (add 499 (c15 s h eq) (add 532 (c331 s h eq) (add 733 (c64 s h eq) (add 535 (c26 s h eq) (add 637 (c47 s h eq) (add 1569 (c84 s h eq) (add 1575 (c86 s h eq) (add 1578 (c88 s h eq) (add 2349 (c112 s h eq) (add 1593 (c90 s h eq) (add 1599 (c92 s h eq) (add 1602 (c93 s h eq) (add 1605 (c95 s h eq) (add 1989 (c108 s h eq) (add 1737 (c100 s h eq) (add 1743 (c102 s h eq) (add 1746 (c104 s h eq) (add 1749 (c106 s h eq) (add 1641 (c96 s h eq) (add 2037 (c109 s h eq) (add 1650 (c98 s h eq) (add 685 (c340 s h eq) (add 1647 (c339 s h eq) (add 451 (c129 s h eq) (add 1581 (c261 s h eq) (add 1653 (c312 s h eq) (add 496 (c1 s h) (add 1557 (c5 s h) (add 0 (c130 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c343 : Cut (present s) (2^1606) (2^685 ||| 2^544 ||| 2^541 ||| 2^469) := propagate (add 448 (c10 s h eq) (add 547 (c30 s h eq) (add 517 (c21 s h eq) (add 553 (c34 s h eq) (add 721 (c60 s h eq) (add 565 (c38 s h eq) (add 499 (c15 s h eq) (add 532 (c331 s h eq) (add 733 (c64 s h eq) (add 535 (c26 s h eq) (add 637 (c47 s h eq) (add 451 (c322 s h eq) (add 496 (c323 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c344 : Cut (present s) (2^1654) (2^545 ||| 2^544 ||| 2^541 ||| 2^469) := propagate (add 448 (c10 s h eq) (add 547 (c30 s h eq) (add 517 (c21 s h eq) (add 553 (c34 s h eq) (add 721 (c60 s h eq) (add 565 (c38 s h eq) (add 499 (c15 s h eq) (add 532 (c331 s h eq) (add 733 (c64 s h eq) (add 535 (c26 s h eq) (add 637 (c47 s h eq) (add 1569 (c84 s h eq) (add 1575 (c86 s h eq) (add 1578 (c88 s h eq) (add 2349 (c112 s h eq) (add 1593 (c90 s h eq) (add 1599 (c92 s h eq) (add 1602 (c93 s h eq) (add 1605 (c95 s h eq) (add 1989 (c108 s h eq) (add 1737 (c100 s h eq) (add 1743 (c102 s h eq) (add 1746 (c104 s h eq) (add 1749 (c106 s h eq) (add 1641 (c96 s h eq) (add 2037 (c109 s h eq) (add 1650 (c98 s h eq) (add 685 (c340 s h eq) (add 1647 (c339 s h eq) (add 451 (c254 s h eq) (add 1581 (c262 s h eq) (add 1653 (c315 s h eq) (add 496 (c1 s h) (add 1557 (c5 s h) (add 0 (c255 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c345 : Cut (present s) (2^470 ||| 2^1600) (2^685 ||| 2^544) := propagate (add 532 (c331 s h eq) (add 541 (c163 s h eq) (add 496 (c136 s h eq) (add 0 (c326 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c346 : Cut (present s) (2^451 ||| 2^470) 0 := propagate (add 642 (c50 s h eq) (add 516 (c20 s h eq) (add 519 (c23 s h eq) (add 648 (c51 s h eq) (add 522 (c24 s h eq) (add 660 (c52 s h eq) (add 405 (c7 s h eq) (add 534 (c25 s h eq) (add 537 (c28 s h eq) (add 546 (c29 s h eq) (add 675 (c53 s h eq) (add 549 (c32 s h eq) (add 423 (c8 s h eq) (add 552 (c33 s h eq) (add 684 (c54 s h eq) (add 558 (c36 s h eq) (add 687 (c56 s h eq) (add 564 (c37 s h eq) (add 567 (c40 s h eq) (add 696 (c57 s h eq) (add 441 (c9 s h eq) (add 570 (c41 s h eq) (add 1989 (c108 s h eq) (add 708 (c58 s h eq) (add 453 (c12 s h eq) (add 591 (c42 s h eq) (add 720 (c59 s h eq) (add 723 (c62 s h eq) (add 726 (c63 s h eq) (add 2037 (c109 s h eq) (add 612 (c43 s h eq) (add 489 (c13 s h eq) (add 639 (c49 s h eq) (add 498 (c14 s h eq) (add 627 (c44 s h eq) (add 636 (c46 s h eq) (add 501 (c17 s h eq) (add 630 (c45 s h eq) (add 507 (c18 s h eq) (add 510 (c19 s h eq) (add 678 (c191 s h eq) (add 540 (c187 s h eq) (add 531 (c186 s h eq) (add 474 (c185 s h eq) (add 471 (c184 s h eq) (add 468 (c183 s h eq) (add 462 (c182 s h eq) (add 447 (c166 s h eq) (add 426 (c165 s h eq) (add 450 (c176 s h eq) (add 495 (c180 s h eq) (add 543 (c188 s h eq) (add 555 (c189 s h eq) (add 594 (c190 s h eq) (add 690 (c192 s h eq) (add 459 (c181 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c347 : Cut (present s) (2^470 ||| 2^544) 0 := propagate (add 447 (c166 s h eq) (add 426 (c165 s h eq) (add 495 (c292 s h eq) (add 543 (c294 s h eq) (add 555 (c295 s h eq) (add 594 (c296 s h eq) (add 0 (c338 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c348 : Cut (present s) (2^875 ||| 2^1581) (2^873) := propagate (add 897 (c75 s h eq) (add 2349 (c112 s h eq) (add 807 (c65 s h eq) (add 969 (c77 s h eq) (add 810 (c67 s h eq) (add 993 (c83 s h eq) (add 846 (c71 s h eq) (add 990 (c81 s h eq) (add 825 (c69 s h eq) (add 987 (c79 s h eq) (add 894 (c73 s h eq) (add 891 (c268 s h eq) (add 849 (c266 s h eq) (add 813 (c264 s h eq) (add 789 (c263 s h eq) (add 843 (c127 s h eq) (add 801 (c273 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c349 : Cut (present s) (2^470) (2^545 ||| 2^469) := propagate (add 448 (c10 s h eq) (add 547 (c30 s h eq) (add 517 (c21 s h eq) (add 553 (c34 s h eq) (add 721 (c60 s h eq) (add 565 (c38 s h eq) (add 499 (c15 s h eq) (add 532 (c331 s h eq) (add 733 (c64 s h eq) (add 535 (c26 s h eq) (add 637 (c47 s h eq) (add 1570 (c85 s h eq) (add 1576 (c87 s h eq) (add 1579 (c89 s h eq) (add 2350 (c113 s h eq) (add 1594 (c91 s h eq) (add 1603 (c94 s h eq) (add 2374 (c115 s h eq) (add 1738 (c101 s h eq) (add 1744 (c103 s h eq) (add 1747 (c105 s h eq) (add 2518 (c119 s h eq) (add 1750 (c107 s h eq) (add 1642 (c97 s h eq) (add 2422 (c117 s h eq) (add 1651 (c99 s h eq) (add 1569 (c84 s h eq) (add 1575 (c86 s h eq) (add 1578 (c88 s h eq) (add 1593 (c90 s h eq) (add 1599 (c92 s h eq) (add 1602 (c93 s h eq) (add 1605 (c95 s h eq) (add 1989 (c108 s h eq) (add 1737 (c100 s h eq) (add 1743 (c102 s h eq) (add 1746 (c104 s h eq) (add 1749 (c106 s h eq) (add 1641 (c96 s h eq) (add 2037 (c109 s h eq) (add 1650 (c98 s h eq) (add 897 (c75 s h eq) (add 2349 (c112 s h eq) (add 807 (c65 s h eq) (add 969 (c77 s h eq) (add 810 (c67 s h eq) (add 993 (c83 s h eq) (add 846 (c71 s h eq) (add 990 (c81 s h eq) (add 825 (c69 s h eq) (add 987 (c79 s h eq) (add 894 (c73 s h eq) (add 685 (c340 s h eq) (add 1647 (c339 s h eq) (add 541 (c163 s h eq) (add 451 (c346 s h eq) (add 544 (c347 s h eq) (add 1582 (c342 s h eq) (add 1606 (c343 s h eq) (add 1654 (c344 s h eq) (add 1600 (c345 s h eq) (add 496 (c1 s h) (add 1648 (c173 s h eq) (add 1558 (c6 s h) (add 1557 (c123 s h eq) (add 1653 (c319 s h eq) (add 1581 (c5 s h) (add 789 (c263 s h eq) (add 813 (c264 s h eq) (add 849 (c266 s h eq) (add 891 (c268 s h eq) (add 843 (c265 s h eq) (add 801 (c270 s h eq) (add 873 (c3 s h) (add 0 (c267 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c350 : Cut (present s) (2^1581) (2^791) := propagate (add 897 (c75 s h eq) (add 2349 (c112 s h eq) (add 807 (c65 s h eq) (add 969 (c77 s h eq) (add 810 (c67 s h eq) (add 993 (c83 s h eq) (add 846 (c71 s h eq) (add 990 (c81 s h eq) (add 825 (c69 s h eq) (add 987 (c79 s h eq) (add 894 (c73 s h eq) (add 896 (c74 s h eq) (add 2435 (c118 s h eq) (add 809 (c66 s h eq) (add 812 (c68 s h eq) (add 2351 (c114 s h eq) (add 899 (c76 s h eq) (add 827 (c70 s h eq) (add 971 (c78 s h eq) (add 848 (c72 s h eq) (add 2387 (c116 s h eq) (add 989 (c80 s h eq) (add 992 (c82 s h eq) (add 789 (c263 s h eq) (add 813 (c264 s h eq) (add 843 (c265 s h eq) (add 849 (c266 s h eq) (add 873 (c267 s h eq) (add 891 (c268 s h eq) (add 845 (c271 s h eq) (add 875 (c348 s h eq) (add 801 (c3 s h) (add 803 (c258 s h eq) (add 815 (c259 s h eq) (add 851 (c272 s h eq) (add 893 (c274 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c351 : Cut (present s) (2^542) (2^469 ||| 2^451) := propagate (add 541 (c307 s h eq) (add 0 (c336 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c352 : Cut (present s) (2^497 ||| 2^1653) 0 := propagate (add 1570 (c85 s h eq) (add 1576 (c87 s h eq) (add 1579 (c89 s h eq) (add 2350 (c113 s h eq) (add 1594 (c91 s h eq) (add 1603 (c94 s h eq) (add 2374 (c115 s h eq) (add 1738 (c101 s h eq) (add 1744 (c103 s h eq) (add 1747 (c105 s h eq) (add 2518 (c119 s h eq) (add 1750 (c107 s h eq) (add 1642 (c97 s h eq) (add 2422 (c117 s h eq) (add 1651 (c99 s h eq) (add 1654 (c315 s h eq) (add 1648 (c314 s h eq) (add 1600 (c313 s h eq) (add 1582 (c312 s h eq) (add 1558 (c318 s h eq) (add 1606 (c321 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c353 : Cut (present s) (2^1653) (2^545 ||| 2^469 ||| 2^452) := propagate (add 449 (c11 s h eq) (add 518 (c22 s h eq) (add 2081 (c110 s h eq) (add 548 (c31 s h eq) (add 554 (c35 s h eq) (add 686 (c55 s h eq) (add 722 (c61 s h eq) (add 566 (c39 s h eq) (add 500 (c16 s h eq) (add 536 (c27 s h eq) (add 2084 (c111 s h eq) (add 638 (c48 s h eq) (add 470 (c349 s h eq) (add 451 (c316 s h eq) (add 542 (c351 s h eq) (add 497 (c352 s h eq) (add 533 (c2 s h) (add 541 (c304 s h eq) (add 0 (c335 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c354 : Cut (present s) (2^533) (2^469) := propagate (add 642 (c50 s h eq) (add 516 (c20 s h eq) (add 519 (c23 s h eq) (add 648 (c51 s h eq) (add 522 (c24 s h eq) (add 660 (c52 s h eq) (add 405 (c7 s h eq) (add 534 (c25 s h eq) (add 537 (c28 s h eq) (add 546 (c29 s h eq) (add 675 (c53 s h eq) (add 549 (c32 s h eq) (add 423 (c8 s h eq) (add 552 (c33 s h eq) (add 684 (c54 s h eq) (add 558 (c36 s h eq) (add 687 (c56 s h eq) (add 564 (c37 s h eq) (add 567 (c40 s h eq) (add 696 (c57 s h eq) (add 441 (c9 s h eq) (add 570 (c41 s h eq) (add 1989 (c108 s h eq) (add 708 (c58 s h eq) (add 453 (c12 s h eq) (add 591 (c42 s h eq) (add 720 (c59 s h eq) (add 723 (c62 s h eq) (add 726 (c63 s h eq) (add 2037 (c109 s h eq) (add 612 (c43 s h eq) (add 489 (c13 s h eq) (add 639 (c49 s h eq) (add 498 (c14 s h eq) (add 627 (c44 s h eq) (add 636 (c46 s h eq) (add 501 (c17 s h eq) (add 630 (c45 s h eq) (add 507 (c18 s h eq) (add 510 (c19 s h eq) (add 426 (c193 s h eq) (add 447 (c194 s h eq) (add 459 (c195 s h eq) (add 462 (c196 s h eq) (add 468 (c197 s h eq) (add 471 (c198 s h eq) (add 474 (c199 s h eq) (add 495 (c200 s h eq) (add 531 (c201 s h eq) (add 540 (c202 s h eq) (add 543 (c203 s h eq) (add 555 (c204 s h eq) (add 594 (c205 s h eq) (add 690 (c207 s h eq) (add 541 (c304 s h eq) (add 451 (c335 s h eq) (add 450 (c176 s h eq) (add 678 (c206 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c355 : Cut (present s) (2^497 ||| 2^1557) 0 := propagate (add 1570 (c85 s h eq) (add 1576 (c87 s h eq) (add 1579 (c89 s h eq) (add 2350 (c113 s h eq) (add 1594 (c91 s h eq) (add 1603 (c94 s h eq) (add 2374 (c115 s h eq) (add 1738 (c101 s h eq) (add 1744 (c103 s h eq) (add 1747 (c105 s h eq) (add 2518 (c119 s h eq) (add 1750 (c107 s h eq) (add 1642 (c97 s h eq) (add 2422 (c117 s h eq) (add 1651 (c99 s h eq) (add 1606 (c120 s h eq) (add 1582 (c128 s h eq) (add 1600 (c135 s h eq) (add 1648 (c172 s h eq) (add 1654 (c253 s h eq) (add 1558 (c122 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c356 : Cut (present s) (2^542) (2^469) := propagate (add 451 (c175 s h eq) (add 0 (c351 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c357 : Cut (present s) 0 (2^545 ||| 2^469 ||| 2^452) := propagate (add 449 (c11 s h eq) (add 518 (c22 s h eq) (add 2081 (c110 s h eq) (add 548 (c31 s h eq) (add 554 (c35 s h eq) (add 686 (c55 s h eq) (add 722 (c61 s h eq) (add 566 (c39 s h eq) (add 500 (c16 s h eq) (add 536 (c27 s h eq) (add 2084 (c111 s h eq) (add 638 (c48 s h eq) (add 1569 (c84 s h eq) (add 1575 (c86 s h eq) (add 1578 (c88 s h eq) (add 2349 (c112 s h eq) (add 1593 (c90 s h eq) (add 1599 (c92 s h eq) (add 1602 (c93 s h eq) (add 1605 (c95 s h eq) (add 1989 (c108 s h eq) (add 1737 (c100 s h eq) (add 1743 (c102 s h eq) (add 1746 (c104 s h eq) (add 1749 (c106 s h eq) (add 1641 (c96 s h eq) (add 2037 (c109 s h eq) (add 1650 (c98 s h eq) (add 542 (c356 s h eq) (add 533 (c354 s h eq) (add 470 (c349 s h eq) (add 1647 (c339 s h eq) (add 791 (c341 s h eq) (add 1581 (c350 s h eq) (add 1653 (c353 s h eq) (add 497 (c2 s h) (add 1557 (c5 s h) (add 0 (c355 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c358 : Cut (present s) 0 (2^545 ||| 2^469) := propagate (add 448 (c10 s h eq) (add 547 (c30 s h eq) (add 517 (c21 s h eq) (add 553 (c34 s h eq) (add 721 (c60 s h eq) (add 565 (c38 s h eq) (add 499 (c15 s h eq) (add 532 (c331 s h eq) (add 733 (c64 s h eq) (add 535 (c26 s h eq) (add 637 (c47 s h eq) (add 642 (c50 s h eq) (add 516 (c20 s h eq) (add 519 (c23 s h eq) (add 648 (c51 s h eq) (add 522 (c24 s h eq) (add 660 (c52 s h eq) (add 405 (c7 s h eq) (add 534 (c25 s h eq) (add 537 (c28 s h eq) (add 546 (c29 s h eq) (add 675 (c53 s h eq) (add 549 (c32 s h eq) (add 423 (c8 s h eq) (add 552 (c33 s h eq) (add 684 (c54 s h eq) (add 558 (c36 s h eq) (add 687 (c56 s h eq) (add 564 (c37 s h eq) (add 567 (c40 s h eq) (add 696 (c57 s h eq) (add 441 (c9 s h eq) (add 570 (c41 s h eq) (add 1989 (c108 s h eq) (add 708 (c58 s h eq) (add 453 (c12 s h eq) (add 591 (c42 s h eq) (add 720 (c59 s h eq) (add 723 (c62 s h eq) (add 726 (c63 s h eq) (add 2037 (c109 s h eq) (add 612 (c43 s h eq) (add 489 (c13 s h eq) (add 639 (c49 s h eq) (add 498 (c14 s h eq) (add 627 (c44 s h eq) (add 636 (c46 s h eq) (add 501 (c17 s h eq) (add 630 (c45 s h eq) (add 507 (c18 s h eq) (add 510 (c19 s h eq) (add 685 (c340 s h eq) (add 452 (c357 s h eq) (add 451 (c138 s h eq) (add 496 (c139 s h eq) (add 541 (c140 s h eq) (add 426 (c142 s h eq) (add 447 (c143 s h eq) (add 450 (c144 s h eq) (add 678 (c158 s h eq) (add 462 (c227 s h eq) (add 471 (c229 s h eq) (add 474 (c230 s h eq) (add 495 (c231 s h eq) (add 540 (c233 s h eq) (add 555 (c235 s h eq) (add 594 (c236 s h eq) (add 690 (c237 s h eq) (add 544 (c1 s h) (add 459 (c290 s h eq) (add 468 (c291 s h eq) (add 531 (c293 s h eq) (add 543 (c294 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c359 : Cut (present s) (2^452 ||| 2^469) 0 := propagate (add 642 (c50 s h eq) (add 516 (c20 s h eq) (add 519 (c23 s h eq) (add 648 (c51 s h eq) (add 522 (c24 s h eq) (add 660 (c52 s h eq) (add 405 (c7 s h eq) (add 534 (c25 s h eq) (add 537 (c28 s h eq) (add 546 (c29 s h eq) (add 675 (c53 s h eq) (add 549 (c32 s h eq) (add 423 (c8 s h eq) (add 552 (c33 s h eq) (add 684 (c54 s h eq) (add 558 (c36 s h eq) (add 687 (c56 s h eq) (add 564 (c37 s h eq) (add 567 (c40 s h eq) (add 696 (c57 s h eq) (add 441 (c9 s h eq) (add 570 (c41 s h eq) (add 1989 (c108 s h eq) (add 708 (c58 s h eq) (add 453 (c12 s h eq) (add 591 (c42 s h eq) (add 720 (c59 s h eq) (add 723 (c62 s h eq) (add 726 (c63 s h eq) (add 2037 (c109 s h eq) (add 612 (c43 s h eq) (add 489 (c13 s h eq) (add 639 (c49 s h eq) (add 498 (c14 s h eq) (add 627 (c44 s h eq) (add 636 (c46 s h eq) (add 501 (c17 s h eq) (add 630 (c45 s h eq) (add 507 (c18 s h eq) (add 510 (c19 s h eq) (add 540 (c288 s h eq) (add 474 (c287 s h eq) (add 471 (c286 s h eq) (add 462 (c285 s h eq) (add 678 (c239 s h eq) (add 531 (c232 s h eq) (add 468 (c228 s h eq) (add 447 (c225 s h eq) (add 426 (c224 s h eq) (add 450 (c144 s h eq) (add 495 (c231 s h eq) (add 543 (c234 s h eq) (add 555 (c235 s h eq) (add 594 (c236 s h eq) (add 690 (c237 s h eq) (add 459 (c226 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c360 : Cut (present s) 0 (2^545) := propagate (add 1569 (c84 s h eq) (add 1575 (c86 s h eq) (add 1578 (c88 s h eq) (add 2349 (c112 s h eq) (add 1593 (c90 s h eq) (add 1599 (c92 s h eq) (add 1602 (c93 s h eq) (add 1605 (c95 s h eq) (add 1989 (c108 s h eq) (add 1737 (c100 s h eq) (add 1743 (c102 s h eq) (add 1746 (c104 s h eq) (add 1749 (c106 s h eq) (add 1641 (c96 s h eq) (add 2037 (c109 s h eq) (add 1650 (c98 s h eq) (add 1647 (c339 s h eq) (add 791 (c341 s h eq) (add 1581 (c350 s h eq) (add 469 (c358 s h eq) (add 452 (c359 s h eq) (add 497 (c328 s h eq) (add 1653 (c352 s h eq) (add 1557 (c355 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c361 : Cut (present s) (2^426) 0 := propagate (add 545 (c360 s h eq) (add 0 (c208 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c362 : Cut (present s) (2^447) 0 := propagate (add 545 (c360 s h eq) (add 0 (c209 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c363 : Cut (present s) (2^459) 0 := propagate (add 545 (c360 s h eq) (add 0 (c210 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c364 : Cut (present s) (2^462) 0 := propagate (add 545 (c360 s h eq) (add 0 (c211 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c365 : Cut (present s) (2^471) 0 := propagate (add 545 (c360 s h eq) (add 0 (c213 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c366 : Cut (present s) (2^474) 0 := propagate (add 545 (c360 s h eq) (add 0 (c214 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c367 : Cut (present s) (2^495) 0 := propagate (add 545 (c360 s h eq) (add 0 (c215 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c368 : Cut (present s) (2^531) 0 := propagate (add 545 (c360 s h eq) (add 0 (c216 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c369 : Cut (present s) (2^540) 0 := propagate (add 545 (c360 s h eq) (add 0 (c217 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c370 : Cut (present s) (2^543) 0 := propagate (add 545 (c360 s h eq) (add 0 (c218 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c371 : Cut (present s) (2^555) 0 := propagate (add 545 (c360 s h eq) (add 0 (c219 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c372 : Cut (present s) (2^594) 0 := propagate (add 545 (c360 s h eq) (add 0 (c220 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c373 : Cut (present s) (2^690) 0 := propagate (add 545 (c360 s h eq) (add 0 (c221 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c374 : Cut (present s) (2^685) 0 := propagate (add 545 (c360 s h eq) (add 0 (c247 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c375 : Cut (present s) (2^496) 0 := propagate (add 545 (c360 s h eq) (add 0 (c309 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c376 : Cut (present s) (2^541) 0 := propagate (add 545 (c360 s h eq) (add 0 (c310 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c377 : Cut (present s) (2^544) 0 := propagate (add 545 (c360 s h eq) (add 0 (c311 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c378 : Cut (present s) (2^469) 0 := propagate (add 545 (c360 s h eq) (add 642 (c50 s h eq) (add 516 (c20 s h eq) (add 519 (c23 s h eq) (add 648 (c51 s h eq) (add 522 (c24 s h eq) (add 531 (c368 s h eq) (add 660 (c52 s h eq) (add 405 (c7 s h eq) (add 534 (c25 s h eq) (add 537 (c28 s h eq) (add 540 (c369 s h eq) (add 459 (c363 s h eq) (add 546 (c29 s h eq) (add 675 (c53 s h eq) (add 549 (c32 s h eq) (add 690 (c373 s h eq) (add 423 (c8 s h eq) (add 552 (c33 s h eq) (add 426 (c361 s h eq) (add 555 (c371 s h eq) (add 684 (c54 s h eq) (add 558 (c36 s h eq) (add 687 (c56 s h eq) (add 564 (c37 s h eq) (add 567 (c40 s h eq) (add 696 (c57 s h eq) (add 441 (c9 s h eq) (add 570 (c41 s h eq) (add 447 (c362 s h eq) (add 594 (c372 s h eq) (add 1989 (c108 s h eq) (add 708 (c58 s h eq) (add 453 (c12 s h eq) (add 495 (c367 s h eq) (add 462 (c364 s h eq) (add 591 (c42 s h eq) (add 720 (c59 s h eq) (add 474 (c366 s h eq) (add 723 (c62 s h eq) (add 543 (c370 s h eq) (add 726 (c63 s h eq) (add 471 (c365 s h eq) (add 2037 (c109 s h eq) (add 612 (c43 s h eq) (add 489 (c13 s h eq) (add 639 (c49 s h eq) (add 498 (c14 s h eq) (add 627 (c44 s h eq) (add 636 (c46 s h eq) (add 501 (c17 s h eq) (add 630 (c45 s h eq) (add 507 (c18 s h eq) (add 510 (c19 s h eq) (add 468 (c228 s h eq) (add 678 (c239 s h eq) (add 450 (c238 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c379 : Cut (present s) 0 (2^451) := propagate (add 469 (c378 s h eq) (add 637 (c47 s h eq) (add 535 (c26 s h eq) (add 733 (c64 s h eq) (add 532 (c331 s h eq) (add 499 (c15 s h eq) (add 496 (c375 s h eq) (add 565 (c38 s h eq) (add 544 (c377 s h eq) (add 721 (c60 s h eq) (add 685 (c374 s h eq) (add 553 (c34 s h eq) (add 517 (c21 s h eq) (add 547 (c30 s h eq) (add 541 (c376 s h eq) (add 448 (c10 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c380 : Cut (present s) (2^450) 0 := propagate (add 451 (c379 s h eq) (add 0 (c176 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c381 : Cut (present s) (2^678) 0 := propagate (add 451 (c379 s h eq) (add 0 (c206 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c382 : Cut (present s) (2^468) 0 := propagate (add 451 (c379 s h eq) (add 545 (c360 s h eq) (add 0 (c212 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c383 : Cut (present s) 0 0 := propagate (add 678 (c381 s h eq) (add 468 (c382 s h eq) (add 510 (c19 s h eq) (add 507 (c18 s h eq) (add 630 (c45 s h eq) (add 501 (c17 s h eq) (add 636 (c46 s h eq) (add 627 (c44 s h eq) (add 498 (c14 s h eq) (add 639 (c49 s h eq) (add 489 (c13 s h eq) (add 612 (c43 s h eq) (add 2037 (c109 s h eq) (add 471 (c365 s h eq) (add 726 (c63 s h eq) (add 543 (c370 s h eq) (add 723 (c62 s h eq) (add 474 (c366 s h eq) (add 720 (c59 s h eq) (add 591 (c42 s h eq) (add 462 (c364 s h eq) (add 495 (c367 s h eq) (add 453 (c12 s h eq) (add 708 (c58 s h eq) (add 1989 (c108 s h eq) (add 594 (c372 s h eq) (add 447 (c362 s h eq) (add 570 (c41 s h eq) (add 441 (c9 s h eq) (add 696 (c57 s h eq) (add 567 (c40 s h eq) (add 564 (c37 s h eq) (add 450 (c380 s h eq) (add 687 (c56 s h eq) (add 558 (c36 s h eq) (add 684 (c54 s h eq) (add 555 (c371 s h eq) (add 426 (c361 s h eq) (add 552 (c33 s h eq) (add 423 (c8 s h eq) (add 690 (c373 s h eq) (add 549 (c32 s h eq) (add 675 (c53 s h eq) (add 546 (c29 s h eq) (add 459 (c363 s h eq) (add 540 (c369 s h eq) (add 537 (c28 s h eq) (add 534 (c25 s h eq) (add 405 (c7 s h eq) (add 660 (c52 s h eq) (add 531 (c368 s h eq) (add 522 (c24 s h eq) (add 648 (c51 s h eq) (add 519 (c23 s h eq) (add 516 (c20 s h eq) (add 642 (c50 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
theorem close : False := c383 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch9x56
