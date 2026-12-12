module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch3x59
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 3) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 17248163936)
include s h in
private theorem c0 : Cut (present s) 0 15779788120757383844621291071348816036994248260700139777295192527853858839424596420812178051051903871893237115014106378950480204051156379788566522798819055524300045914365007432489913604819166404089455995326630369728409317445734679218301894247021634576745674356023678736584840693237720589371169176194389805602329466407814949332341463723276762077771047982836224704899684653985823989817137000102425528052326997871871741305487903421479135567396668920501553813866428161917633497362526858833807230762097399085206305893390568115076733729210847624461674939037655400651256997462923355123706944193335824477870276561367728128 := fullCut s h 0 0 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 366197955941418411080711292404585306574655988948423653345060165526076932336955790219038759669699733932994594435996853818146367583492080510087279395046263095483468065349903221989538132687235907909457102451996960198106579262211219024382461089720035021607040725196125781508222842318336880085572118851943091222236970859659784942517039342784868591778561805969409159670076076653606050426421439113562423296 := fullCut s h 0 1 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 281938483492482009784068629121973879109996966536316533758832907603940611986954232509393236911844900227399164556602445945573028378320132598410650245246746325746868708647574477192153420564520664331497714012762084126818735236428958396597134106187395747875640357409460907364135344713364057649436254232338603240369503342482728533559973238773348793788350736224920534540046662983361901807098281133321907331535946237974115176041251809509098704443099657631288805595103734467689561457844149919917442557509861029106976854353829713743751646741072787488582628180100826322283727548025139816936222013857500511402277369066354149047135687933952 := fullCut s h 0 2 (by decide +kernel)
include s h in
private theorem c3 : Cut (present s) 0 131661808029361064474122541992202249544316172470474290896938957889657411706431738059855987100606116738608709863898114516322696806682779725395040361126073989754846342223650752839934282507553095228819445591564242224229100999549808158043220482537489286899542806927109262299798576702052364647531326323060875437512721666750074776997535476182203425877180132644316747229054774152039239489909739619565858950733097477210916661273595932862154975486733211236934977856115374782889534405558756640456929799999612893623074054031315854589893488001197339401112402065307295537919656957061311417574224622227353166093142154542799036666592299822329672506917182380656933857453023124070940353625706951216331704509662665407234834432 := fullCut s h 1 0 (by decide +kernel)
include s h in
private theorem c4 : Cut (present s) 0 807084534829346052000738164411111821727102398382667829913897586551049010976044938609610860929094231275710343192075749173106740061836104929254009611375026743867929252152013075630058861647261047956716574331300668737103015769100960611132440388887979860673653795650691481419391297609697821434820419314931690194720554796874781985595220174224186916297282239536314048409374854624276328079452299137083105644828323023327309343502439860191132295123746108088186621397144685127635380736953775176301614479157471026728669017470034158553460110507229608936480405773479094045627756106270048443248761372019265906513325315130747444969362220367091975671772212610165199801293552814258471230230044799550000927594421706038395157152481258581847327989220687779463708028844534297574506496 := fullCut s h 1 2 (by decide +kernel)
include s h in
private theorem c5 : Cut (present s) 0 131661808029361064474122541992202249544316172470474290896938957889657411706431738059855987100621896526729467247742735807394045622719773973655740500903369182282700201063075349260746496757744702557223539560238878943788777605243547517133491490249863081367485816316075004353758780298009296947450610509398675120787982325680672194292869173059050965025353837387839832379189032911252743597053915697949673816782326298261859265006729274213217034120042049446588865825168210288898541652614811056087406568983409097113231778859170089310330059118614777387484047318704512841436875308326567342664116121697026263523536489630775015428199168659410272636528989843672088965346111959357445180450935888767355552628058004100179034112 := fullCut s h 2 0 (by decide +kernel)
include s h in
private theorem c6 : Cut (present s) 0 98521061380535406738371357960340798550671679490072019840614393003574840954990572617487597269042883013256254278833738007996886158899600264931972355904199847965759265535618950366668985056050173183329079519440045546898027242240292814364379982115388109994034911141043078023389701604841241273511377816197992840846141199344151715760841625135931488687443298788331745410480359965930964669290905006019898672479302096576555813348912737650977423052216283550934897323544753077663507672410882050387342461218642769089890072777999720205690748781264395396629197217640046922840710918057480392349265974005319190590502967126906817502888240060430185583160445604818081509846575278809257474034546108547043098819329797541220238765217398837376015017668055968500959158842121978380288 := fullCut s h 2 1 (by decide +kernel)
include s h eq in
private theorem c7 : Cut (present s) (2^405) 0 := oneCut s h eq 405 132 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^417) 0 := oneCut s h eq 417 4436 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^423) 0 := oneCut s h eq 423 132 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^447) 0 := oneCut s h eq 447 132 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^448) 0 := oneCut s h eq 448 132 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^449) 0 := oneCut s h eq 449 132 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^450) 0 := oneCut s h eq 450 132 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^453) 0 := oneCut s h eq 453 132 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^462) 0 := oneCut s h eq 462 5258 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^468) 0 := oneCut s h eq 468 132 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^471) 0 := oneCut s h eq 471 132 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^489) 0 := oneCut s h eq 489 4436 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^490) 0 := oneCut s h eq 490 4436 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^491) 0 := oneCut s h eq 491 4436 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^495) 0 := oneCut s h eq 495 132 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^496) 0 := oneCut s h eq 496 132 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^497) 0 := oneCut s h eq 497 132 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^498) 0 := oneCut s h eq 498 132 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^501) 0 := oneCut s h eq 501 132 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^507) 0 := oneCut s h eq 507 4436 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^508) 0 := oneCut s h eq 508 4436 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^509) 0 := oneCut s h eq 509 4436 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^510) 0 := oneCut s h eq 510 4436 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^513) 0 := oneCut s h eq 513 4436 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^516) 0 := oneCut s h eq 516 132 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^519) 0 := oneCut s h eq 519 132 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^534) 0 := oneCut s h eq 534 1026 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^535) 0 := oneCut s h eq 535 1026 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^536) 0 := oneCut s h eq 536 1026 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^537) 0 := oneCut s h eq 537 1026 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^538) 0 := oneCut s h eq 538 1026 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^539) 0 := oneCut s h eq 539 1026 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^540) 0 := oneCut s h eq 540 132 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^541) 0 := oneCut s h eq 541 132 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^542) 0 := oneCut s h eq 542 132 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^543) 0 := oneCut s h eq 543 132 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^544) 0 := oneCut s h eq 544 132 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^545) 0 := oneCut s h eq 545 132 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^546) 0 := oneCut s h eq 546 132 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^549) 0 := oneCut s h eq 549 132 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^553) 0 := oneCut s h eq 553 5260 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^554) 0 := oneCut s h eq 554 5260 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^555) 0 := oneCut s h eq 555 5161 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^556) 0 := oneCut s h eq 556 5161 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^557) 0 := oneCut s h eq 557 5161 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^558) 0 := oneCut s h eq 558 1026 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^561) 0 := oneCut s h eq 561 1026 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^564) 0 := oneCut s h eq 564 4220 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^567) 0 := oneCut s h eq 567 4220 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^591) 0 := oneCut s h eq 591 68 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^603) 0 := oneCut s h eq 603 4300 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^627) 0 := oneCut s h eq 627 80 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^628) 0 := oneCut s h eq 628 80 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^629) 0 := oneCut s h eq 629 80 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^630) 0 := oneCut s h eq 630 80 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^633) 0 := oneCut s h eq 633 80 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^636) 0 := oneCut s h eq 636 68 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^639) 0 := oneCut s h eq 639 68 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^648) 0 := oneCut s h eq 648 80 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^651) 0 := oneCut s h eq 651 80 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^675) 0 := oneCut s h eq 675 5217 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^676) 0 := oneCut s h eq 676 5217 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^677) 0 := oneCut s h eq 677 5217 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^681) 0 := oneCut s h eq 681 5123 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^684) 0 := oneCut s h eq 684 68 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^687) 0 := oneCut s h eq 687 68 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^696) 0 := oneCut s h eq 696 4300 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^699) 0 := oneCut s h eq 699 4300 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^720) 0 := oneCut s h eq 720 80 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^721) 0 := oneCut s h eq 721 80 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^722) 0 := oneCut s h eq 722 80 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^723) 0 := oneCut s h eq 723 80 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^724) 0 := oneCut s h eq 724 80 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^725) 0 := oneCut s h eq 725 80 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^726) 0 := oneCut s h eq 726 80 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^729) 0 := oneCut s h eq 729 80 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^807) 0 := oneCut s h eq 807 5196 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^809) 0 := oneCut s h eq 809 5196 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^810) 0 := oneCut s h eq 810 5260 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^812) 0 := oneCut s h eq 812 5260 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^813) 0 := oneCut s h eq 813 5452 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^815) 0 := oneCut s h eq 815 5260 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^825) 0 := oneCut s h eq 825 4300 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^827) 0 := oneCut s h eq 827 4300 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^846) 0 := oneCut s h eq 846 5394 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^848) 0 := oneCut s h eq 848 5394 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^873) 0 := oneCut s h eq 873 4300 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^875) 0 := oneCut s h eq 875 4300 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^891) 0 := oneCut s h eq 891 1056 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^893) 0 := oneCut s h eq 893 1056 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^894) 0 := oneCut s h eq 894 1056 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^896) 0 := oneCut s h eq 896 1056 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^897) 0 := oneCut s h eq 897 1056 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^899) 0 := oneCut s h eq 899 1056 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^969) 0 := oneCut s h eq 969 320 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^971) 0 := oneCut s h eq 971 320 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^987) 0 := oneCut s h eq 987 320 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^989) 0 := oneCut s h eq 989 320 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^990) 0 := oneCut s h eq 990 320 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^992) 0 := oneCut s h eq 992 320 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^993) 0 := oneCut s h eq 993 320 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^995) 0 := oneCut s h eq 995 320 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^1233) 0 := oneCut s h eq 1233 5458 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^1281) 0 := oneCut s h eq 1281 1056 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^1306) 0 := oneCut s h eq 1306 1026 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^1324) 0 := oneCut s h eq 1324 1056 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^1569) 0 := oneCut s h eq 1569 4436 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^1570) 0 := oneCut s h eq 1570 4436 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 5196 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 5196 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5260 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5260 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^1582) 0 := oneCut s h eq 1582 5260 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 4300 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 4300 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^1599) 0 := oneCut s h eq 1599 5968 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 5650 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 5650 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^1605) 0 := oneCut s h eq 1605 5968 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^1641) 0 := oneCut s h eq 1641 4300 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^1642) 0 := oneCut s h eq 1642 4300 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 5665 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 5665 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^1653) 0 := oneCut s h eq 1653 1056 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^1654) 0 := oneCut s h eq 1654 1056 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^1743) 0 := oneCut s h eq 1743 68 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^1744) 0 := oneCut s h eq 1744 68 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^1746) 0 := oneCut s h eq 1746 68 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^1747) 0 := oneCut s h eq 1747 68 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 68 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 68 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^1989) 0 := oneCut s h eq 1989 132 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 132 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^2075) 0 := oneCut s h eq 2075 1026 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^2081) 0 := oneCut s h eq 2081 132 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^2349) 0 := oneCut s h eq 2349 768 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 768 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^2351) 0 := oneCut s h eq 2351 768 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 4436 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 768 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^2422) 0 := oneCut s h eq 2422 768 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^2435) 0 := oneCut s h eq 2435 768 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^2518) 0 := oneCut s h eq 2518 68 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^2531) 0 := oneCut s h eq 2531 320 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^442 ||| 2^443) 0 := pairCut s h eq 443 442 273420364 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^442 ||| 2^533) 0 := pairCut s h eq 533 442 273420364 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^441 ||| 2^442) 0 := pairCut s h eq 441 442 273420364 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^442 ||| 2^1581) 0 := pairCut s h eq 1581 442 134353964 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^442 ||| 2^1650) 0 := pairCut s h eq 1650 442 134354472 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^461 ||| 2^1737) 0 := pairCut s h eq 1737 461 340859020 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^459 ||| 2^461) 0 := pairCut s h eq 459 461 8913032 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^461 ||| 2^465) 0 := pairCut s h eq 465 461 8913032 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^442 ||| 2^531) 0 := pairCut s h eq 531 442 273420364 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^461 ||| 2^552) 0 := pairCut s h eq 552 461 8913032 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^442 ||| 2^585) 0 := pairCut s h eq 585 442 335748099 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^442 ||| 2^678) 0 := pairCut s h eq 678 442 67247234 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^460 ||| 2^461) 0 := pairCut s h eq 461 460 8913032 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^459 ||| 2^460) 0 := pairCut s h eq 459 460 8913032 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^460 ||| 2^465) 0 := pairCut s h eq 465 460 8913032 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^443 ||| 2^1581) 0 := pairCut s h eq 1581 443 134353964 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^443 ||| 2^1650) 0 := pairCut s h eq 1650 443 134354472 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^460 ||| 2^1737) 0 := pairCut s h eq 1737 460 340859020 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^441 ||| 2^443) 0 := pairCut s h eq 441 443 273420364 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^443 ||| 2^531) 0 := pairCut s h eq 531 443 273420364 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^443 ||| 2^552) 0 := pairCut s h eq 552 443 142612008 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^443 ||| 2^585) 0 := pairCut s h eq 585 443 335748099 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^443 ||| 2^678) 0 := pairCut s h eq 678 443 67247234 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^533 ||| 2^789) 0 := pairCut s h eq 789 533 402855236 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^533 ||| 2^791) 0 := pairCut s h eq 791 533 402855236 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^533 ||| 2^1581) 0 := pairCut s h eq 1581 533 69211212 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^441 ||| 2^533) 0 := pairCut s h eq 441 533 273420364 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^531 ||| 2^533) 0 := pairCut s h eq 531 533 3145776 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^533 ||| 2^552) 0 := pairCut s h eq 552 533 3145776 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^849 ||| 2^1557) 0 := pairCut s h eq 849 1557 201331824 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^1557 ||| 2^1558) 0 := pairCut s h eq 1558 1557 201337976 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^1557 ||| 2^1606) 0 := pairCut s h eq 1606 1557 100668528 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^801 ||| 2^803) 0 := pairCut s h eq 803 801 273944660 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^801 ||| 2^851) 0 := pairCut s h eq 851 801 285937931 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^585 ||| 2^801) 0 := pairCut s h eq 585 801 335746244 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^460 ||| 2^533 ||| 2^845 ||| 2^1600) 0 := manyCut s h eq {460,533,845,1600} {0,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^801 ||| 2^1738) 0 := pairCut s h eq 1738 801 469963888 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^460 ||| 2^678 ||| 2^801 ||| 2^845 ||| 2^1651) 0 := manyCut s h eq {460,678,801,845,1651} {0,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^843 ||| 2^845) 0 := pairCut s h eq 845 843 17826064 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^843 ||| 2^851) 0 := pairCut s h eq 851 843 17826064 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^460 ||| 2^533 ||| 2^843 ||| 2^1600) 0 := manyCut s h eq {460,533,843,1600} {0,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^585 ||| 2^843) 0 := pairCut s h eq 585 843 474027204 (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^803 ||| 2^1738) 0 := pairCut s h eq 1738 803 469963888 (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^460 ||| 2^678 ||| 2^803 ||| 2^843 ||| 2^1651) 0 := manyCut s h eq {460,678,803,843,1651} {0,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^585 ||| 2^1650) 0 := pairCut s h eq 585 1650 469965352 (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^678 ||| 2^1650) 0 := pairCut s h eq 678 1650 67247138 (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) (2^443 ||| 2^532) 0 := pairCut s h eq 443 532 273420364 (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^532 ||| 2^533) 0 := pairCut s h eq 533 532 3145776 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^532 ||| 2^789) 0 := pairCut s h eq 789 532 402855236 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^532 ||| 2^791) 0 := pairCut s h eq 791 532 402855236 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^441 ||| 2^532) 0 := pairCut s h eq 441 532 273420364 (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^532 ||| 2^1581) 0 := pairCut s h eq 1581 532 69211212 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^531 ||| 2^532) 0 := pairCut s h eq 531 532 3145776 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^461 ||| 2^532 ||| 2^845 ||| 2^1600) 0 := manyCut s h eq {461,532,845,1600} {0,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^461 ||| 2^678 ||| 2^801 ||| 2^845 ||| 2^1651) 0 := manyCut s h eq {461,678,801,845,1651} {0,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^461 ||| 2^532 ||| 2^843 ||| 2^1600) 0 := manyCut s h eq {461,532,843,1600} {0,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^461 ||| 2^678 ||| 2^803 ||| 2^843 ||| 2^1651) 0 := manyCut s h eq {461,678,803,843,1651} {0,3,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^533) (2^460) := propagate (add 535 (c34 s h eq) (add 1306 (c111 s h eq) (add 538 (c37 s h eq) (add 541 (c40 s h eq) (add 544 (c43 s h eq) (add 676 (c68 s h eq) (add 553 (c47 s h eq) (add 1324 (c112 s h eq) (add 556 (c50 s h eq) (add 724 (c79 s h eq) (add 448 (c11 s h eq) (add 721 (c76 s h eq) (add 628 (c59 s h eq) (add 508 (c27 s h eq) (add 490 (c19 s h eq) (add 496 (c22 s h eq) (add 442 (c152 s h eq) (add 532 (c198 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^1737) 0 := propagate (add 536 (c35 s h eq) (add 2075 (c140 s h eq) (add 539 (c38 s h eq) (add 542 (c41 s h eq) (add 2081 (c141 s h eq) (add 545 (c44 s h eq) (add 677 (c69 s h eq) (add 554 (c48 s h eq) (add 557 (c51 s h eq) (add 725 (c80 s h eq) (add 449 (c12 s h eq) (add 722 (c77 s h eq) (add 629 (c60 s h eq) (add 509 (c28 s h eq) (add 491 (c20 s h eq) (add 497 (c23 s h eq) (add 535 (c34 s h eq) (add 1306 (c111 s h eq) (add 538 (c37 s h eq) (add 541 (c40 s h eq) (add 544 (c43 s h eq) (add 676 (c68 s h eq) (add 553 (c47 s h eq) (add 1324 (c112 s h eq) (add 556 (c50 s h eq) (add 724 (c79 s h eq) (add 448 (c11 s h eq) (add 721 (c76 s h eq) (add 628 (c59 s h eq) (add 508 (c27 s h eq) (add 490 (c19 s h eq) (add 496 (c22 s h eq) (add 461 (c156 s h eq) (add 460 (c168 s h eq) (add 533 (c208 s h eq) (add 443 (c2 s h) (add 442 (c151 s h eq) (add 532 (c197 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^442) (2^1557) := propagate (add 1737 (c209 s h eq) (add 1569 (c113 s h eq) (add 1575 (c115 s h eq) (add 1578 (c117 s h eq) (add 2349 (c142 s h eq) (add 1593 (c120 s h eq) (add 1599 (c122 s h eq) (add 1602 (c123 s h eq) (add 1605 (c125 s h eq) (add 1989 (c138 s h eq) (add 2037 (c139 s h eq) (add 1743 (c132 s h eq) (add 1746 (c134 s h eq) (add 1749 (c136 s h eq) (add 1641 (c126 s h eq) (add 1647 (c128 s h eq) (add 1653 (c130 s h eq) (add 1581 (c154 s h eq) (add 1650 (c155 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^443) (2^1557) := propagate (add 1737 (c209 s h eq) (add 1569 (c113 s h eq) (add 1575 (c115 s h eq) (add 1578 (c117 s h eq) (add 2349 (c142 s h eq) (add 1593 (c120 s h eq) (add 1599 (c122 s h eq) (add 1602 (c123 s h eq) (add 1605 (c125 s h eq) (add 1989 (c138 s h eq) (add 2037 (c139 s h eq) (add 1743 (c132 s h eq) (add 1746 (c134 s h eq) (add 1749 (c136 s h eq) (add 1641 (c126 s h eq) (add 1647 (c128 s h eq) (add 1653 (c130 s h eq) (add 1581 (c166 s h eq) (add 1650 (c167 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^461) (2^1557) := propagate (add 535 (c34 s h eq) (add 1306 (c111 s h eq) (add 538 (c37 s h eq) (add 541 (c40 s h eq) (add 544 (c43 s h eq) (add 676 (c68 s h eq) (add 553 (c47 s h eq) (add 1324 (c112 s h eq) (add 556 (c50 s h eq) (add 724 (c79 s h eq) (add 448 (c11 s h eq) (add 721 (c76 s h eq) (add 628 (c59 s h eq) (add 508 (c27 s h eq) (add 490 (c19 s h eq) (add 496 (c22 s h eq) (add 1737 (c209 s h eq) (add 1569 (c113 s h eq) (add 1575 (c115 s h eq) (add 1578 (c117 s h eq) (add 2349 (c142 s h eq) (add 1593 (c120 s h eq) (add 1599 (c122 s h eq) (add 1602 (c123 s h eq) (add 1605 (c125 s h eq) (add 1743 (c132 s h eq) (add 1746 (c134 s h eq) (add 1749 (c136 s h eq) (add 1641 (c126 s h eq) (add 1647 (c128 s h eq) (add 1653 (c130 s h eq) (add 513 (c30 s h eq) (add 516 (c31 s h eq) (add 519 (c32 s h eq) (add 648 (c65 s h eq) (add 651 (c66 s h eq) (add 405 (c7 s h eq) (add 534 (c33 s h eq) (add 537 (c36 s h eq) (add 540 (c39 s h eq) (add 543 (c42 s h eq) (add 417 (c8 s h eq) (add 546 (c45 s h eq) (add 675 (c67 s h eq) (add 549 (c46 s h eq) (add 423 (c9 s h eq) (add 681 (c70 s h eq) (add 555 (c49 s h eq) (add 684 (c71 s h eq) (add 558 (c52 s h eq) (add 687 (c72 s h eq) (add 1281 (c110 s h eq) (add 561 (c53 s h eq) (add 564 (c54 s h eq) (add 567 (c55 s h eq) (add 696 (c73 s h eq) (add 699 (c74 s h eq) (add 447 (c10 s h eq) (add 450 (c13 s h eq) (add 1989 (c138 s h eq) (add 453 (c14 s h eq) (add 2037 (c139 s h eq) (add 1233 (c109 s h eq) (add 462 (c15 s h eq) (add 591 (c56 s h eq) (add 720 (c75 s h eq) (add 729 (c82 s h eq) (add 723 (c78 s h eq) (add 468 (c16 s h eq) (add 726 (c81 s h eq) (add 471 (c17 s h eq) (add 639 (c64 s h eq) (add 603 (c57 s h eq) (add 489 (c18 s h eq) (add 495 (c21 s h eq) (add 498 (c24 s h eq) (add 627 (c58 s h eq) (add 636 (c63 s h eq) (add 501 (c25 s h eq) (add 630 (c61 s h eq) (add 633 (c62 s h eq) (add 507 (c26 s h eq) (add 510 (c29 s h eq) (add 442 (c210 s h eq) (add 459 (c157 s h eq) (add 465 (c158 s h eq) (add 552 (c160 s h eq) (add 460 (c163 s h eq) (add 532 (c1 s h) (add 441 (c201 s h eq) (add 1581 (c202 s h eq) (add 531 (c203 s h eq) (add 1650 (c5 s h) (add 585 (c195 s h eq) (add 678 (c196 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) 0 (2^1557) := propagate (add 536 (c35 s h eq) (add 2075 (c140 s h eq) (add 539 (c38 s h eq) (add 542 (c41 s h eq) (add 2081 (c141 s h eq) (add 545 (c44 s h eq) (add 677 (c69 s h eq) (add 554 (c48 s h eq) (add 557 (c51 s h eq) (add 725 (c80 s h eq) (add 449 (c12 s h eq) (add 722 (c77 s h eq) (add 629 (c60 s h eq) (add 509 (c28 s h eq) (add 491 (c20 s h eq) (add 497 (c23 s h eq) (add 1737 (c209 s h eq) (add 1569 (c113 s h eq) (add 1575 (c115 s h eq) (add 1578 (c117 s h eq) (add 2349 (c142 s h eq) (add 1593 (c120 s h eq) (add 1599 (c122 s h eq) (add 1602 (c123 s h eq) (add 1605 (c125 s h eq) (add 1743 (c132 s h eq) (add 1746 (c134 s h eq) (add 1749 (c136 s h eq) (add 1641 (c126 s h eq) (add 1647 (c128 s h eq) (add 1653 (c130 s h eq) (add 513 (c30 s h eq) (add 516 (c31 s h eq) (add 519 (c32 s h eq) (add 648 (c65 s h eq) (add 651 (c66 s h eq) (add 405 (c7 s h eq) (add 534 (c33 s h eq) (add 537 (c36 s h eq) (add 540 (c39 s h eq) (add 543 (c42 s h eq) (add 417 (c8 s h eq) (add 546 (c45 s h eq) (add 675 (c67 s h eq) (add 549 (c46 s h eq) (add 423 (c9 s h eq) (add 681 (c70 s h eq) (add 555 (c49 s h eq) (add 684 (c71 s h eq) (add 558 (c52 s h eq) (add 687 (c72 s h eq) (add 1281 (c110 s h eq) (add 561 (c53 s h eq) (add 564 (c54 s h eq) (add 567 (c55 s h eq) (add 696 (c73 s h eq) (add 699 (c74 s h eq) (add 447 (c10 s h eq) (add 450 (c13 s h eq) (add 1989 (c138 s h eq) (add 453 (c14 s h eq) (add 2037 (c139 s h eq) (add 1233 (c109 s h eq) (add 462 (c15 s h eq) (add 591 (c56 s h eq) (add 720 (c75 s h eq) (add 729 (c82 s h eq) (add 723 (c78 s h eq) (add 468 (c16 s h eq) (add 726 (c81 s h eq) (add 471 (c17 s h eq) (add 639 (c64 s h eq) (add 603 (c57 s h eq) (add 489 (c18 s h eq) (add 495 (c21 s h eq) (add 498 (c24 s h eq) (add 627 (c58 s h eq) (add 636 (c63 s h eq) (add 501 (c25 s h eq) (add 630 (c61 s h eq) (add 633 (c62 s h eq) (add 507 (c26 s h eq) (add 510 (c29 s h eq) (add 443 (c211 s h eq) (add 461 (c212 s h eq) (add 533 (c2 s h) (add 1581 (c176 s h eq) (add 441 (c177 s h eq) (add 531 (c178 s h eq) (add 552 (c179 s h eq) (add 460 (c208 s h eq) (add 1650 (c5 s h) (add 459 (c164 s h eq) (add 465 (c165 s h eq) (add 585 (c195 s h eq) (add 678 (c196 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^849) 0 := propagate (add 1557 (c213 s h eq) (add 0 (c180 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c215 : Cut (present s) (2^1558) 0 := propagate (add 1557 (c213 s h eq) (add 0 (c181 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^1606) 0 := propagate (add 1557 (c213 s h eq) (add 0 (c182 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^531) (2^460) := propagate (add 535 (c34 s h eq) (add 1306 (c111 s h eq) (add 538 (c37 s h eq) (add 541 (c40 s h eq) (add 544 (c43 s h eq) (add 676 (c68 s h eq) (add 553 (c47 s h eq) (add 1324 (c112 s h eq) (add 556 (c50 s h eq) (add 724 (c79 s h eq) (add 448 (c11 s h eq) (add 721 (c76 s h eq) (add 628 (c59 s h eq) (add 508 (c27 s h eq) (add 490 (c19 s h eq) (add 496 (c22 s h eq) (add 442 (c159 s h eq) (add 532 (c203 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c218 : Cut (present s) (2^442) (2^678 ||| 2^585 ||| 2^552 ||| 2^533 ||| 2^531) := propagate (add 536 (c35 s h eq) (add 2075 (c140 s h eq) (add 539 (c38 s h eq) (add 542 (c41 s h eq) (add 2081 (c141 s h eq) (add 545 (c44 s h eq) (add 677 (c69 s h eq) (add 554 (c48 s h eq) (add 557 (c51 s h eq) (add 725 (c80 s h eq) (add 449 (c12 s h eq) (add 722 (c77 s h eq) (add 629 (c60 s h eq) (add 509 (c28 s h eq) (add 491 (c20 s h eq) (add 497 (c23 s h eq) (add 513 (c30 s h eq) (add 516 (c31 s h eq) (add 519 (c32 s h eq) (add 648 (c65 s h eq) (add 651 (c66 s h eq) (add 405 (c7 s h eq) (add 534 (c33 s h eq) (add 537 (c36 s h eq) (add 540 (c39 s h eq) (add 543 (c42 s h eq) (add 417 (c8 s h eq) (add 546 (c45 s h eq) (add 675 (c67 s h eq) (add 549 (c46 s h eq) (add 423 (c9 s h eq) (add 681 (c70 s h eq) (add 555 (c49 s h eq) (add 684 (c71 s h eq) (add 558 (c52 s h eq) (add 687 (c72 s h eq) (add 1281 (c110 s h eq) (add 561 (c53 s h eq) (add 564 (c54 s h eq) (add 567 (c55 s h eq) (add 696 (c73 s h eq) (add 699 (c74 s h eq) (add 447 (c10 s h eq) (add 450 (c13 s h eq) (add 1989 (c138 s h eq) (add 453 (c14 s h eq) (add 2037 (c139 s h eq) (add 1233 (c109 s h eq) (add 462 (c15 s h eq) (add 591 (c56 s h eq) (add 720 (c75 s h eq) (add 729 (c82 s h eq) (add 723 (c78 s h eq) (add 468 (c16 s h eq) (add 726 (c81 s h eq) (add 471 (c17 s h eq) (add 639 (c64 s h eq) (add 603 (c57 s h eq) (add 489 (c18 s h eq) (add 495 (c21 s h eq) (add 498 (c24 s h eq) (add 627 (c58 s h eq) (add 636 (c63 s h eq) (add 501 (c25 s h eq) (add 630 (c61 s h eq) (add 633 (c62 s h eq) (add 507 (c26 s h eq) (add 510 (c29 s h eq) (add 443 (c151 s h eq) (add 441 (c153 s h eq) (add 461 (c2 s h) (add 459 (c157 s h eq) (add 465 (c158 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) 0 (2^678 ||| 2^585 ||| 2^552 ||| 2^533 ||| 2^460) := propagate (add 535 (c34 s h eq) (add 1306 (c111 s h eq) (add 538 (c37 s h eq) (add 541 (c40 s h eq) (add 544 (c43 s h eq) (add 676 (c68 s h eq) (add 553 (c47 s h eq) (add 1324 (c112 s h eq) (add 556 (c50 s h eq) (add 724 (c79 s h eq) (add 448 (c11 s h eq) (add 721 (c76 s h eq) (add 628 (c59 s h eq) (add 508 (c27 s h eq) (add 490 (c19 s h eq) (add 496 (c22 s h eq) (add 536 (c35 s h eq) (add 2075 (c140 s h eq) (add 539 (c38 s h eq) (add 542 (c41 s h eq) (add 2081 (c141 s h eq) (add 545 (c44 s h eq) (add 677 (c69 s h eq) (add 554 (c48 s h eq) (add 557 (c51 s h eq) (add 725 (c80 s h eq) (add 449 (c12 s h eq) (add 722 (c77 s h eq) (add 629 (c60 s h eq) (add 509 (c28 s h eq) (add 491 (c20 s h eq) (add 497 (c23 s h eq) (add 513 (c30 s h eq) (add 516 (c31 s h eq) (add 519 (c32 s h eq) (add 648 (c65 s h eq) (add 651 (c66 s h eq) (add 405 (c7 s h eq) (add 534 (c33 s h eq) (add 537 (c36 s h eq) (add 540 (c39 s h eq) (add 543 (c42 s h eq) (add 417 (c8 s h eq) (add 546 (c45 s h eq) (add 675 (c67 s h eq) (add 549 (c46 s h eq) (add 423 (c9 s h eq) (add 681 (c70 s h eq) (add 555 (c49 s h eq) (add 684 (c71 s h eq) (add 558 (c52 s h eq) (add 687 (c72 s h eq) (add 1281 (c110 s h eq) (add 561 (c53 s h eq) (add 564 (c54 s h eq) (add 567 (c55 s h eq) (add 696 (c73 s h eq) (add 699 (c74 s h eq) (add 447 (c10 s h eq) (add 450 (c13 s h eq) (add 1989 (c138 s h eq) (add 453 (c14 s h eq) (add 2037 (c139 s h eq) (add 1233 (c109 s h eq) (add 462 (c15 s h eq) (add 591 (c56 s h eq) (add 720 (c75 s h eq) (add 729 (c82 s h eq) (add 723 (c78 s h eq) (add 468 (c16 s h eq) (add 726 (c81 s h eq) (add 471 (c17 s h eq) (add 639 (c64 s h eq) (add 603 (c57 s h eq) (add 489 (c18 s h eq) (add 495 (c21 s h eq) (add 498 (c24 s h eq) (add 627 (c58 s h eq) (add 636 (c63 s h eq) (add 501 (c25 s h eq) (add 630 (c61 s h eq) (add 633 (c62 s h eq) (add 507 (c26 s h eq) (add 510 (c29 s h eq) (add 531 (c217 s h eq) (add 442 (c218 s h eq) (add 532 (c1 s h) (add 443 (c197 s h eq) (add 441 (c201 s h eq) (add 461 (c2 s h) (add 459 (c157 s h eq) (add 465 (c158 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^552) (2^533) := propagate (add 536 (c35 s h eq) (add 2075 (c140 s h eq) (add 539 (c38 s h eq) (add 542 (c41 s h eq) (add 2081 (c141 s h eq) (add 545 (c44 s h eq) (add 677 (c69 s h eq) (add 554 (c48 s h eq) (add 557 (c51 s h eq) (add 725 (c80 s h eq) (add 449 (c12 s h eq) (add 722 (c77 s h eq) (add 629 (c60 s h eq) (add 509 (c28 s h eq) (add 491 (c20 s h eq) (add 497 (c23 s h eq) (add 461 (c160 s h eq) (add 443 (c171 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^585) (2^460) := propagate (add 535 (c34 s h eq) (add 1306 (c111 s h eq) (add 538 (c37 s h eq) (add 541 (c40 s h eq) (add 544 (c43 s h eq) (add 676 (c68 s h eq) (add 553 (c47 s h eq) (add 1324 (c112 s h eq) (add 556 (c50 s h eq) (add 724 (c79 s h eq) (add 448 (c11 s h eq) (add 721 (c76 s h eq) (add 628 (c59 s h eq) (add 508 (c27 s h eq) (add 490 (c19 s h eq) (add 496 (c22 s h eq) (add 1281 (c110 s h eq) (add 849 (c214 s h eq) (add 897 (c99 s h eq) (add 807 (c83 s h eq) (add 810 (c85 s h eq) (add 2349 (c142 s h eq) (add 813 (c87 s h eq) (add 825 (c89 s h eq) (add 969 (c101 s h eq) (add 1233 (c109 s h eq) (add 846 (c91 s h eq) (add 993 (c107 s h eq) (add 990 (c105 s h eq) (add 987 (c103 s h eq) (add 894 (c97 s h eq) (add 891 (c95 s h eq) (add 873 (c93 s h eq) (add 442 (c161 s h eq) (add 801 (c185 s h eq) (add 843 (c192 s h eq) (add 532 (c1 s h) (add 789 (c3 s h) (add 0 (c199 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^461 ||| 2^532 ||| 2^678 ||| 2^801) 0 := propagate (add 896 (c98 s h eq) (add 899 (c100 s h eq) (add 809 (c84 s h eq) (add 812 (c86 s h eq) (add 2351 (c144 s h eq) (add 815 (c88 s h eq) (add 827 (c90 s h eq) (add 971 (c102 s h eq) (add 2531 (c150 s h eq) (add 848 (c92 s h eq) (add 2387 (c146 s h eq) (add 2435 (c148 s h eq) (add 989 (c104 s h eq) (add 995 (c108 s h eq) (add 992 (c106 s h eq) (add 893 (c96 s h eq) (add 875 (c94 s h eq) (add 1558 (c215 s h eq) (add 1570 (c114 s h eq) (add 1576 (c116 s h eq) (add 1579 (c118 s h eq) (add 2350 (c143 s h eq) (add 1582 (c119 s h eq) (add 1594 (c121 s h eq) (add 1603 (c124 s h eq) (add 1606 (c216 s h eq) (add 2374 (c145 s h eq) (add 2518 (c149 s h eq) (add 1744 (c133 s h eq) (add 1747 (c135 s h eq) (add 2422 (c147 s h eq) (add 1750 (c137 s h eq) (add 1642 (c127 s h eq) (add 1648 (c129 s h eq) (add 1654 (c131 s h eq) (add 791 (c200 s h eq) (add 803 (c183 s h eq) (add 851 (c184 s h eq) (add 1738 (c187 s h eq) (add 845 (c4 s h) (add 1600 (c204 s h eq) (add 1651 (c205 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) 0 (2^585 ||| 2^552 ||| 2^533 ||| 2^460) := propagate (add 1654 (c131 s h eq) (add 1648 (c129 s h eq) (add 1642 (c127 s h eq) (add 1750 (c137 s h eq) (add 2422 (c147 s h eq) (add 1747 (c135 s h eq) (add 1744 (c133 s h eq) (add 2518 (c149 s h eq) (add 2374 (c145 s h eq) (add 1606 (c216 s h eq) (add 1603 (c124 s h eq) (add 1594 (c121 s h eq) (add 1582 (c119 s h eq) (add 2350 (c143 s h eq) (add 1579 (c118 s h eq) (add 1576 (c116 s h eq) (add 1570 (c114 s h eq) (add 1558 (c215 s h eq) (add 875 (c94 s h eq) (add 893 (c96 s h eq) (add 992 (c106 s h eq) (add 995 (c108 s h eq) (add 989 (c104 s h eq) (add 2435 (c148 s h eq) (add 2387 (c146 s h eq) (add 848 (c92 s h eq) (add 2531 (c150 s h eq) (add 971 (c102 s h eq) (add 827 (c90 s h eq) (add 815 (c88 s h eq) (add 2351 (c144 s h eq) (add 812 (c86 s h eq) (add 809 (c84 s h eq) (add 899 (c100 s h eq) (add 896 (c98 s h eq) (add 873 (c93 s h eq) (add 891 (c95 s h eq) (add 894 (c97 s h eq) (add 987 (c103 s h eq) (add 990 (c105 s h eq) (add 993 (c107 s h eq) (add 846 (c91 s h eq) (add 1233 (c109 s h eq) (add 969 (c101 s h eq) (add 825 (c89 s h eq) (add 813 (c87 s h eq) (add 2349 (c142 s h eq) (add 810 (c85 s h eq) (add 807 (c83 s h eq) (add 897 (c99 s h eq) (add 849 (c214 s h eq) (add 1281 (c110 s h eq) (add 497 (c23 s h eq) (add 491 (c20 s h eq) (add 509 (c28 s h eq) (add 629 (c60 s h eq) (add 722 (c77 s h eq) (add 449 (c12 s h eq) (add 725 (c80 s h eq) (add 557 (c51 s h eq) (add 554 (c48 s h eq) (add 677 (c69 s h eq) (add 545 (c44 s h eq) (add 2081 (c141 s h eq) (add 542 (c41 s h eq) (add 539 (c38 s h eq) (add 2075 (c140 s h eq) (add 536 (c35 s h eq) (add 496 (c22 s h eq) (add 490 (c19 s h eq) (add 508 (c27 s h eq) (add 628 (c59 s h eq) (add 721 (c76 s h eq) (add 448 (c11 s h eq) (add 724 (c79 s h eq) (add 556 (c50 s h eq) (add 1324 (c112 s h eq) (add 553 (c47 s h eq) (add 676 (c68 s h eq) (add 544 (c43 s h eq) (add 541 (c40 s h eq) (add 538 (c37 s h eq) (add 1306 (c111 s h eq) (add 535 (c34 s h eq) (add 678 (c219 s h eq) (add 442 (c162 s h eq) (add 443 (c173 s h eq) (add 532 (c1 s h) (add 461 (c2 s h) (add 789 (c199 s h eq) (add 791 (c200 s h eq) (add 801 (c222 s h eq) (add 843 (c3 s h) (add 845 (c189 s h eq) (add 851 (c190 s h eq) (add 1600 (c206 s h eq) (add 803 (c4 s h) (add 1738 (c193 s h eq) (add 1651 (c207 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) 0 (2^533 ||| 2^460) := propagate (add 552 (c220 s h eq) (add 585 (c221 s h eq) (add 0 (c223 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) 0 (2^533) := propagate (add 536 (c35 s h eq) (add 2075 (c140 s h eq) (add 539 (c38 s h eq) (add 542 (c41 s h eq) (add 2081 (c141 s h eq) (add 545 (c44 s h eq) (add 677 (c69 s h eq) (add 554 (c48 s h eq) (add 557 (c51 s h eq) (add 725 (c80 s h eq) (add 449 (c12 s h eq) (add 722 (c77 s h eq) (add 629 (c60 s h eq) (add 509 (c28 s h eq) (add 491 (c20 s h eq) (add 497 (c23 s h eq) (add 513 (c30 s h eq) (add 516 (c31 s h eq) (add 519 (c32 s h eq) (add 648 (c65 s h eq) (add 651 (c66 s h eq) (add 405 (c7 s h eq) (add 534 (c33 s h eq) (add 537 (c36 s h eq) (add 540 (c39 s h eq) (add 543 (c42 s h eq) (add 417 (c8 s h eq) (add 546 (c45 s h eq) (add 675 (c67 s h eq) (add 549 (c46 s h eq) (add 423 (c9 s h eq) (add 681 (c70 s h eq) (add 555 (c49 s h eq) (add 684 (c71 s h eq) (add 558 (c52 s h eq) (add 687 (c72 s h eq) (add 1281 (c110 s h eq) (add 561 (c53 s h eq) (add 564 (c54 s h eq) (add 567 (c55 s h eq) (add 696 (c73 s h eq) (add 699 (c74 s h eq) (add 447 (c10 s h eq) (add 450 (c13 s h eq) (add 1989 (c138 s h eq) (add 453 (c14 s h eq) (add 2037 (c139 s h eq) (add 1233 (c109 s h eq) (add 462 (c15 s h eq) (add 591 (c56 s h eq) (add 720 (c75 s h eq) (add 729 (c82 s h eq) (add 723 (c78 s h eq) (add 468 (c16 s h eq) (add 726 (c81 s h eq) (add 471 (c17 s h eq) (add 639 (c64 s h eq) (add 603 (c57 s h eq) (add 489 (c18 s h eq) (add 495 (c21 s h eq) (add 498 (c24 s h eq) (add 627 (c58 s h eq) (add 636 (c63 s h eq) (add 501 (c25 s h eq) (add 630 (c61 s h eq) (add 633 (c62 s h eq) (add 507 (c26 s h eq) (add 510 (c29 s h eq) (add 552 (c220 s h eq) (add 460 (c224 s h eq) (add 461 (c163 s h eq) (add 459 (c164 s h eq) (add 465 (c165 s h eq) (add 443 (c2 s h) (add 441 (c169 s h eq) (add 531 (c170 s h eq) (add 585 (c172 s h eq) (add 678 (c173 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^789) 0 := propagate (add 533 (c225 s h eq) (add 0 (c174 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^791) 0 := propagate (add 533 (c225 s h eq) (add 0 (c175 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^441) 0 := propagate (add 533 (c225 s h eq) (add 0 (c177 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^531) 0 := propagate (add 533 (c225 s h eq) (add 0 (c178 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) (2^552) 0 := propagate (add 533 (c225 s h eq) (add 0 (c179 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c231 : Cut (present s) 0 (2^460) := propagate (add 533 (c225 s h eq) (add 0 (c208 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c232 : Cut (present s) (2^459) 0 := propagate (add 460 (c231 s h eq) (add 0 (c164 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^465) 0 := propagate (add 460 (c231 s h eq) (add 0 (c165 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) (2^678 ||| 2^843) 0 := propagate (add 533 (c225 s h eq) (add 896 (c98 s h eq) (add 899 (c100 s h eq) (add 791 (c227 s h eq) (add 809 (c84 s h eq) (add 812 (c86 s h eq) (add 2351 (c144 s h eq) (add 815 (c88 s h eq) (add 827 (c90 s h eq) (add 971 (c102 s h eq) (add 2531 (c150 s h eq) (add 848 (c92 s h eq) (add 2387 (c146 s h eq) (add 2435 (c148 s h eq) (add 989 (c104 s h eq) (add 995 (c108 s h eq) (add 992 (c106 s h eq) (add 893 (c96 s h eq) (add 875 (c94 s h eq) (add 460 (c231 s h eq) (add 1558 (c215 s h eq) (add 1570 (c114 s h eq) (add 1576 (c116 s h eq) (add 1579 (c118 s h eq) (add 2350 (c143 s h eq) (add 1582 (c119 s h eq) (add 1594 (c121 s h eq) (add 1603 (c124 s h eq) (add 1606 (c216 s h eq) (add 2374 (c145 s h eq) (add 2518 (c149 s h eq) (add 1744 (c133 s h eq) (add 1747 (c135 s h eq) (add 2422 (c147 s h eq) (add 1750 (c137 s h eq) (add 1642 (c127 s h eq) (add 1648 (c129 s h eq) (add 1654 (c131 s h eq) (add 845 (c189 s h eq) (add 851 (c190 s h eq) (add 1600 (c191 s h eq) (add 803 (c4 s h) (add 1738 (c193 s h eq) (add 1651 (c194 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^678) 0 := propagate (add 1281 (c110 s h eq) (add 789 (c226 s h eq) (add 849 (c214 s h eq) (add 897 (c99 s h eq) (add 807 (c83 s h eq) (add 810 (c85 s h eq) (add 2349 (c142 s h eq) (add 813 (c87 s h eq) (add 825 (c89 s h eq) (add 969 (c101 s h eq) (add 1233 (c109 s h eq) (add 846 (c91 s h eq) (add 993 (c107 s h eq) (add 990 (c105 s h eq) (add 987 (c103 s h eq) (add 894 (c97 s h eq) (add 891 (c95 s h eq) (add 873 (c93 s h eq) (add 896 (c98 s h eq) (add 899 (c100 s h eq) (add 791 (c227 s h eq) (add 809 (c84 s h eq) (add 812 (c86 s h eq) (add 2351 (c144 s h eq) (add 815 (c88 s h eq) (add 827 (c90 s h eq) (add 971 (c102 s h eq) (add 2531 (c150 s h eq) (add 848 (c92 s h eq) (add 2387 (c146 s h eq) (add 2435 (c148 s h eq) (add 989 (c104 s h eq) (add 995 (c108 s h eq) (add 992 (c106 s h eq) (add 893 (c96 s h eq) (add 875 (c94 s h eq) (add 533 (c225 s h eq) (add 460 (c231 s h eq) (add 1558 (c215 s h eq) (add 1570 (c114 s h eq) (add 1576 (c116 s h eq) (add 1579 (c118 s h eq) (add 2350 (c143 s h eq) (add 1582 (c119 s h eq) (add 1594 (c121 s h eq) (add 1603 (c124 s h eq) (add 1606 (c216 s h eq) (add 2374 (c145 s h eq) (add 2518 (c149 s h eq) (add 1744 (c133 s h eq) (add 1747 (c135 s h eq) (add 2422 (c147 s h eq) (add 1750 (c137 s h eq) (add 1642 (c127 s h eq) (add 1648 (c129 s h eq) (add 1654 (c131 s h eq) (add 843 (c234 s h eq) (add 801 (c3 s h) (add 803 (c183 s h eq) (add 851 (c184 s h eq) (add 1738 (c187 s h eq) (add 845 (c4 s h) (add 1600 (c186 s h eq) (add 1651 (c188 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) 0 (2^585) := propagate (add 678 (c235 s h eq) (add 510 (c29 s h eq) (add 507 (c26 s h eq) (add 633 (c62 s h eq) (add 630 (c61 s h eq) (add 501 (c25 s h eq) (add 636 (c63 s h eq) (add 627 (c58 s h eq) (add 498 (c24 s h eq) (add 495 (c21 s h eq) (add 489 (c18 s h eq) (add 603 (c57 s h eq) (add 639 (c64 s h eq) (add 471 (c17 s h eq) (add 726 (c81 s h eq) (add 468 (c16 s h eq) (add 723 (c78 s h eq) (add 729 (c82 s h eq) (add 720 (c75 s h eq) (add 591 (c56 s h eq) (add 462 (c15 s h eq) (add 1233 (c109 s h eq) (add 2037 (c139 s h eq) (add 531 (c229 s h eq) (add 453 (c14 s h eq) (add 1989 (c138 s h eq) (add 450 (c13 s h eq) (add 447 (c10 s h eq) (add 699 (c74 s h eq) (add 441 (c228 s h eq) (add 696 (c73 s h eq) (add 567 (c55 s h eq) (add 564 (c54 s h eq) (add 561 (c53 s h eq) (add 1281 (c110 s h eq) (add 687 (c72 s h eq) (add 558 (c52 s h eq) (add 684 (c71 s h eq) (add 555 (c49 s h eq) (add 681 (c70 s h eq) (add 552 (c230 s h eq) (add 423 (c9 s h eq) (add 465 (c233 s h eq) (add 549 (c46 s h eq) (add 675 (c67 s h eq) (add 546 (c45 s h eq) (add 417 (c8 s h eq) (add 543 (c42 s h eq) (add 540 (c39 s h eq) (add 537 (c36 s h eq) (add 534 (c33 s h eq) (add 405 (c7 s h eq) (add 459 (c232 s h eq) (add 651 (c66 s h eq) (add 648 (c65 s h eq) (add 519 (c32 s h eq) (add 516 (c31 s h eq) (add 513 (c30 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^801) 0 := propagate (add 585 (c236 s h eq) (add 0 (c185 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^843) 0 := propagate (add 585 (c236 s h eq) (add 0 (c192 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) 0 0 := propagate (add 843 (c238 s h eq) (add 801 (c237 s h eq) (add 873 (c93 s h eq) (add 891 (c95 s h eq) (add 894 (c97 s h eq) (add 987 (c103 s h eq) (add 990 (c105 s h eq) (add 993 (c107 s h eq) (add 846 (c91 s h eq) (add 1233 (c109 s h eq) (add 969 (c101 s h eq) (add 825 (c89 s h eq) (add 813 (c87 s h eq) (add 2349 (c142 s h eq) (add 810 (c85 s h eq) (add 807 (c83 s h eq) (add 897 (c99 s h eq) (add 849 (c214 s h eq) (add 789 (c226 s h eq) (add 1281 (c110 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
theorem close : False := c239 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch3x59
