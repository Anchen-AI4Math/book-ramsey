module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch3x29
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 3) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 17214087264)
include s h in
private theorem c0 : Cut (present s) 0 15779788120757383844621291071348816036994248260700139777295192527853858839424596420812178051051903871893237115014106378950480204051156379788566522798819055524300045914365007432489913604819166404089455995326630369728409317445734679218301894247021634576745674356023678736584840693237720589371169176194389805602329466407814949332341463723276762077771047982836224704899684653985823989817137000102425528052326997871871741305487903421479135567396668920501553813866428161917633497362526858833807230762097399085206305893390568115076733729210847624461674939037655400651256997462923355123706944193335824477870276561367728128 := fullCut s h 0 0 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 366197955941418411080711292404585306574655988948423653345060165526076932336955790219038759669699733932994594435996853818146367583492080510087279395046263095483468065349903221989538132687235907909457102451996960198106579262211219024382461089720035021607040725196125781508222842318336880085572118851943091222236970859659784942517039342784868591778561805969409159670076076653606050426421439113562423296 := fullCut s h 0 1 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 281938483492482009784068629121973879109996966536316533758832907603940611986954232509393236911844900227399164556602445945573028378320132598410650245246746325746868708647574477192153420564520664331497714012762084126818735236428958396597134106187395747875640357409460907364135344713364057649436254232338603240369503342482728533559973238773348793788350736224920534540046662983361901807098281133321907331535946237974115176041251809509098704443099657631288805595103734467689561457844149919917442557509861029106976854353829713743751646741072787488582628180100826322283727548025139816936222013857500511402277369066354149047135687933952 := fullCut s h 0 2 (by decide +kernel)
include s h in
private theorem c3 : Cut (present s) 0 131661808029361064474122541992202249544316172470474290896938957889657411706431738059855987100606116738608709863898114516322696806682779725395040361126073989754846342223650752839934282507553095228819445591564242224229100999549808158043220482537489286899542806927109262299798576702052364647531326323060875437512721666750074776997535476182203425877180132644316747229054774152039239489909739619565858950733097477210916661273595932862154975486733211236934977856115374782889534405558756640456929799999612893623074054031315854589893488001197339401112402065307295537919656957061311417574224622227353166093142154542799036666592299822329672506917182380656933857453023124070940353625706951216331704509662665407234834432 := fullCut s h 1 0 (by decide +kernel)
include s h in
private theorem c4 : Cut (present s) 0 98521061380535406738371357960340798550671679490072019840614393003574840954990572617487597269042883013256254278833738007996886158899600264931972355904199847965759265535618950366668985056050173183329079519440045546898027242240292814291981702708475088280327590080361859630586416438882637864541550706720105554919191997874908775180859349604139829031061276449704652073995346181706694771282306781862809329639432557480146431409497462596409301523389383825717906121204178549311573171703239254913056044565365690399435224107842226133679388102689717792814602679660436599190510864271543585134473742807667156316053407864319547797448883926243205959458684879393250109663842278984462218118538316903112723628552276863485765051392103037860379182742700251047218399759779867131904 := fullCut s h 1 1 (by decide +kernel)
include s h in
private theorem c5 : Cut (present s) 0 807084534829346052000738164411111821727102398382667829913897586551049010976044938609610860929094231275710343192075749173106740061836104929254009611375026743867929252152013075630058861647261047956716574331300668737103015769100960611132440388887979860673653795650691481419391297609697821434820419314931690194720554796874781985595220174224186916297282239536314048409374854624276328079452299137083105644828323023327309343502439860191132295123746108088186621397144685127635380736953775176301614479157471026728669017470034158553460110507229608936480405773479094045627756106270048443248761372019265906513325315130747444969362220367091975671772212610165199801293552814258471230230044799550000927594421706038395157152481258581847327989220687779463708028844534297574506496 := fullCut s h 1 2 (by decide +kernel)
include s h in
private theorem c6 : Cut (present s) 0 131661808029361064474122541992202249544316172470474290896938957889657411706431738059855987100621896526729467247742735807394045622719773973655740500903369182282700201063075349260746496757744702557223539560238878943788777605243547517133491490249863081367485816316075004353758780298009296947450610509398675120787982325680672194292869173059050965025353837387839832379189032911252743597053915697949673816782326298261859265006729274213217034120042049446588865825168210288898541652614811056087406568983409097113231778859170089310330059118614777387484047318704512841436875308326567342664116121697026263523536489630775015428199168659410272636528989843672088965346111959357445180450935888767355552628058004100179034112 := fullCut s h 2 0 (by decide +kernel)
include s h in
private theorem c7 : Cut (present s) 0 98521061380535406738371357960340798550671679490072019840614393003574840954990572617487597269042883013256254278833738007996886158899600264931972355904199847965759265535618950366668985056050173183329079519440045546898027242240292814364379982115388109994034911141043078023389701604841241273511377816197992840846141199344151715760841625135931488687443298788331745410480359965930964669290905006019898672479302096576555813348912737650977423052216283550934897323544753077663507672410882050387342461218642769089890072777999720205690748781264395396629197217640046922840710918057480392349265974005319190590502967126906817502888240060430185583160445604818081509846575278809257474034546108547043098819329797541220238765217398837376015017668055968500959158842121978380288 := fullCut s h 2 1 (by decide +kernel)
include s h in
private theorem c8 : Cut (present s) 0 807084534829346052000738164411111821727102398382667829913897586551049010976044938609610860929094231275710343192075749173106740061836105211192493103857036527936558374125892185627025397963794806789624178271924147641428105175646681852806142514087449105076233911430003785312203376074242094026629719386547931258535445955067734395471957916789337706969156027599911055485533921896514946525228303346087184627476281918731920312962797981721435639031773561888356521587824822617362360319136377287884591198799180212550689840217370767830978176682726254100542695510639706342533293286683147736696701610050334595444498260060566512437876610721572054413425437582315569255064099230645447392164308408775229304279975534010878965802306468900081326414918559966572928502222653758141104128 := fullCut s h 2 2 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^405) 0 := oneCut s h eq 405 4696 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^417) 0 := oneCut s h eq 417 5258 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^423) 0 := oneCut s h eq 423 5132 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^442) 0 := oneCut s h eq 442 5314 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^443) 0 := oneCut s h eq 443 5314 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^450) 0 := oneCut s h eq 450 5254 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^459) 0 := oneCut s h eq 459 5208 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^460) 0 := oneCut s h eq 460 5208 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^461) 0 := oneCut s h eq 461 5208 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^462) 0 := oneCut s h eq 462 5146 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^465) 0 := oneCut s h eq 465 5208 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^468) 0 := oneCut s h eq 468 4252 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^471) 0 := oneCut s h eq 471 4252 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^489) 0 := oneCut s h eq 489 4696 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^490) 0 := oneCut s h eq 490 4696 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^491) 0 := oneCut s h eq 491 4696 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^495) 0 := oneCut s h eq 495 4696 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^496) 0 := oneCut s h eq 496 4696 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^497) 0 := oneCut s h eq 497 4696 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^498) 0 := oneCut s h eq 498 4696 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^501) 0 := oneCut s h eq 501 4696 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^510) 0 := oneCut s h eq 510 5258 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^516) 0 := oneCut s h eq 516 1028 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^519) 0 := oneCut s h eq 519 1028 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^540) 0 := oneCut s h eq 540 5164 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^541) 0 := oneCut s h eq 541 5164 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^542) 0 := oneCut s h eq 542 5164 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^543) 0 := oneCut s h eq 543 5157 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^544) 0 := oneCut s h eq 544 5157 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^545) 0 := oneCut s h eq 545 5157 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^546) 0 := oneCut s h eq 546 5254 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^549) 0 := oneCut s h eq 549 5157 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^552) 0 := oneCut s h eq 552 5148 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^553) 0 := oneCut s h eq 553 5148 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^554) 0 := oneCut s h eq 554 5148 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^555) 0 := oneCut s h eq 555 5656 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^556) 0 := oneCut s h eq 556 5656 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^558) 0 := oneCut s h eq 558 5258 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^561) 0 := oneCut s h eq 561 5720 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^564) 0 := oneCut s h eq 564 4156 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^567) 0 := oneCut s h eq 567 4156 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^585) 0 := oneCut s h eq 585 5123 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^627) 0 := oneCut s h eq 627 80 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^628) 0 := oneCut s h eq 628 80 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^629) 0 := oneCut s h eq 629 80 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^630) 0 := oneCut s h eq 630 80 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^633) 0 := oneCut s h eq 633 80 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^636) 0 := oneCut s h eq 636 80 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^639) 0 := oneCut s h eq 639 80 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^648) 0 := oneCut s h eq 648 80 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^651) 0 := oneCut s h eq 651 80 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^675) 0 := oneCut s h eq 675 5123 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^676) 0 := oneCut s h eq 676 5123 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^677) 0 := oneCut s h eq 677 5123 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^678) 0 := oneCut s h eq 678 5123 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^681) 0 := oneCut s h eq 681 5123 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^684) 0 := oneCut s h eq 684 5412 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^687) 0 := oneCut s h eq 687 5153 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^699) 0 := oneCut s h eq 699 5217 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^720) 0 := oneCut s h eq 720 80 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^721) 0 := oneCut s h eq 721 80 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^722) 0 := oneCut s h eq 722 80 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^723) 0 := oneCut s h eq 723 80 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^724) 0 := oneCut s h eq 724 80 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^725) 0 := oneCut s h eq 725 80 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^726) 0 := oneCut s h eq 726 80 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^729) 0 := oneCut s h eq 729 80 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^789) 0 := oneCut s h eq 789 4696 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^790) 0 := oneCut s h eq 790 4696 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^791) 0 := oneCut s h eq 791 4696 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^807) 0 := oneCut s h eq 807 5164 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^808) 0 := oneCut s h eq 808 5164 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^809) 0 := oneCut s h eq 809 5164 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^810) 0 := oneCut s h eq 810 5388 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^811) 0 := oneCut s h eq 811 5260 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^812) 0 := oneCut s h eq 812 5260 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^843) 0 := oneCut s h eq 843 5208 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^844) 0 := oneCut s h eq 844 5208 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^845) 0 := oneCut s h eq 845 5208 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^846) 0 := oneCut s h eq 846 5208 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^847) 0 := oneCut s h eq 847 5208 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^848) 0 := oneCut s h eq 848 5208 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^849) 0 := oneCut s h eq 849 5208 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^850) 0 := oneCut s h eq 850 5208 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^851) 0 := oneCut s h eq 851 5208 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^853) 0 := oneCut s h eq 853 4380 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^856) 0 := oneCut s h eq 856 4380 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^859) 0 := oneCut s h eq 859 4380 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^862) 0 := oneCut s h eq 862 4380 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^873) 0 := oneCut s h eq 873 4696 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^874) 0 := oneCut s h eq 874 4696 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^875) 0 := oneCut s h eq 875 4696 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^880) 0 := oneCut s h eq 880 4389 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^883) 0 := oneCut s h eq 883 4696 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^886) 0 := oneCut s h eq 886 4389 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^891) 0 := oneCut s h eq 891 5153 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^892) 0 := oneCut s h eq 892 5153 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^893) 0 := oneCut s h eq 893 5153 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^897) 0 := oneCut s h eq 897 5409 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^899) 0 := oneCut s h eq 899 5409 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^901) 0 := oneCut s h eq 901 4396 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^904) 0 := oneCut s h eq 904 4389 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^907) 0 := oneCut s h eq 907 4396 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^910) 0 := oneCut s h eq 910 4389 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^916) 0 := oneCut s h eq 916 5153 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^922) 0 := oneCut s h eq 922 5409 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^937) 0 := oneCut s h eq 937 5148 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^940) 0 := oneCut s h eq 940 5169 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^943) 0 := oneCut s h eq 943 5432 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^946) 0 := oneCut s h eq 946 5240 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^969) 0 := oneCut s h eq 969 5123 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^970) 0 := oneCut s h eq 970 5123 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^971) 0 := oneCut s h eq 971 5123 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^979) 0 := oneCut s h eq 979 5314 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^982) 0 := oneCut s h eq 982 1088 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^987) 0 := oneCut s h eq 987 5968 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^990) 0 := oneCut s h eq 990 5202 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^991) 0 := oneCut s h eq 991 5202 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^992) 0 := oneCut s h eq 992 5202 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^993) 0 := oneCut s h eq 993 1088 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^994) 0 := oneCut s h eq 994 1088 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^995) 0 := oneCut s h eq 995 1088 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^997) 0 := oneCut s h eq 997 5148 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^1000) 0 := oneCut s h eq 1000 5212 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^1012) 0 := oneCut s h eq 1012 80 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^1015) 0 := oneCut s h eq 1015 80 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^1018) 0 := oneCut s h eq 1018 80 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^1033) 0 := oneCut s h eq 1033 80 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^1036) 0 := oneCut s h eq 1036 80 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^1039) 0 := oneCut s h eq 1039 80 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^1042) 0 := oneCut s h eq 1042 80 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^1060) 0 := oneCut s h eq 1060 5153 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^1066) 0 := oneCut s h eq 1066 5123 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^1081) 0 := oneCut s h eq 1081 5904 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^1084) 0 := oneCut s h eq 1084 5153 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^1087) 0 := oneCut s h eq 1087 5968 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^1090) 0 := oneCut s h eq 1090 1088 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^1233) 0 := oneCut s h eq 1233 1088 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^1306) 0 := oneCut s h eq 1306 1088 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^1324) 0 := oneCut s h eq 1324 5148 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 5164 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 5164 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^1577) 0 := oneCut s h eq 1577 5164 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5644 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5260 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^1580) 0 := oneCut s h eq 1580 5260 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 528 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 528 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^1595) 0 := oneCut s h eq 1595 528 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^1599) 0 := oneCut s h eq 1599 528 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^1600) 0 := oneCut s h eq 1600 528 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^1601) 0 := oneCut s h eq 1601 528 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 528 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 528 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^1604) 0 := oneCut s h eq 1604 528 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^1605) 0 := oneCut s h eq 1605 528 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^1606) 0 := oneCut s h eq 1606 528 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^1607) 0 := oneCut s h eq 1607 528 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^1613) 0 := oneCut s h eq 1613 528 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^1616) 0 := oneCut s h eq 1616 528 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^1619) 0 := oneCut s h eq 1619 528 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^1622) 0 := oneCut s h eq 1622 528 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^1625) 0 := oneCut s h eq 1625 528 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^1628) 0 := oneCut s h eq 1628 528 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^1631) 0 := oneCut s h eq 1631 528 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^1641) 0 := oneCut s h eq 1641 5153 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^1642) 0 := oneCut s h eq 1642 5153 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^1643) 0 := oneCut s h eq 1643 5153 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 1056 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 1056 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^1649) 0 := oneCut s h eq 1649 1056 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^1653) 0 := oneCut s h eq 1653 1056 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^1654) 0 := oneCut s h eq 1654 1056 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^1655) 0 := oneCut s h eq 1655 1056 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^1661) 0 := oneCut s h eq 1661 5153 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^1670) 0 := oneCut s h eq 1670 5132 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^1673) 0 := oneCut s h eq 1673 1056 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^1676) 0 := oneCut s h eq 1676 5164 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^1679) 0 := oneCut s h eq 1679 1056 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^1685) 0 := oneCut s h eq 1685 528 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^1688) 0 := oneCut s h eq 1688 528 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^1691) 0 := oneCut s h eq 1691 528 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^1694) 0 := oneCut s h eq 1694 528 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^1697) 0 := oneCut s h eq 1697 528 (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^1700) 0 := oneCut s h eq 1700 528 (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^1703) 0 := oneCut s h eq 1703 528 (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 5123 (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 5123 (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) (2^1739) 0 := oneCut s h eq 1739 5123 (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^1747) 0 := oneCut s h eq 1747 5314 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^1748) 0 := oneCut s h eq 1748 5314 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 1088 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 1088 (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^1751) 0 := oneCut s h eq 1751 1088 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^1757) 0 := oneCut s h eq 1757 4696 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^1760) 0 := oneCut s h eq 1760 4696 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^1763) 0 := oneCut s h eq 1763 4696 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^1766) 0 := oneCut s h eq 1766 4696 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^1769) 0 := oneCut s h eq 1769 4696 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^1781) 0 := oneCut s h eq 1781 80 (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^1784) 0 := oneCut s h eq 1784 80 (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^1787) 0 := oneCut s h eq 1787 80 (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^1790) 0 := oneCut s h eq 1790 80 (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^1793) 0 := oneCut s h eq 1793 80 (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) (2^1796) 0 := oneCut s h eq 1796 80 (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^1799) 0 := oneCut s h eq 1799 80 (by decide +kernel)
include s h eq in
private theorem c215 : Cut (present s) (2^1829) 0 := oneCut s h eq 1829 5153 (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^1835) 0 := oneCut s h eq 1835 5123 (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^1838) 0 := oneCut s h eq 1838 5412 (by decide +kernel)
include s h eq in
private theorem c218 : Cut (present s) (2^1841) 0 := oneCut s h eq 1841 1056 (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) (2^1847) 0 := oneCut s h eq 1847 1056 (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^1989) 0 := oneCut s h eq 1989 528 (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 1056 (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^2075) 0 := oneCut s h eq 2075 528 (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) (2^2081) 0 := oneCut s h eq 2081 528 (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) (2^2349) 0 := oneCut s h eq 2349 768 (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 768 (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^2351) 0 := oneCut s h eq 2351 768 (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 528 (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 528 (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^2422) 0 := oneCut s h eq 2422 4389 (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) (2^2435) 0 := oneCut s h eq 2435 768 (by decide +kernel)
include s h eq in
private theorem c231 : Cut (present s) (2^2518) 0 := oneCut s h eq 2518 768 (by decide +kernel)
include s h eq in
private theorem c232 : Cut (present s) (2^2531) 0 := oneCut s h eq 2531 4696 (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^448 ||| 2^1582) 0 := pairCut s h eq 1582 448 75504780 (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) (2^448 ||| 2^449) 0 := pairCut s h eq 449 448 8650884 (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^441 ||| 2^448) 0 := pairCut s h eq 441 448 142611522 (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) (2^447 ||| 2^448) 0 := pairCut s h eq 447 448 8650884 (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^448 ||| 2^453) 0 := pairCut s h eq 453 448 8650884 (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^448 ||| 2^826) 0 := pairCut s h eq 826 448 201332876 (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) (2^825 ||| 2^1558) 0 := pairCut s h eq 825 1558 469964112 (by decide +kernel)
include s h eq in
private theorem c240 : Cut (present s) (2^827 ||| 2^1558) 0 := pairCut s h eq 827 1558 469964112 (by decide +kernel)
include s h eq in
private theorem c241 : Cut (present s) (2^1557 ||| 2^1558) 0 := pairCut s h eq 1557 1558 274206808 (by decide +kernel)
include s h eq in
private theorem c242 : Cut (present s) (2^1558 ||| 2^1650) 0 := pairCut s h eq 1650 1558 274206808 (by decide +kernel)
include s h eq in
private theorem c243 : Cut (present s) (2^838 ||| 2^1558) 0 := pairCut s h eq 838 1558 201333856 (by decide +kernel)
include s h eq in
private theorem c244 : Cut (present s) (2^801 ||| 2^815 ||| 2^1558) 0 := manyCut s h eq {801,815,1558} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c245 : Cut (present s) (2^801 ||| 2^1558 ||| 2^1569) 0 := manyCut s h eq {801,1558,1569} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c246 : Cut (present s) (2^801 ||| 2^1558 ||| 2^1581) 0 := manyCut s h eq {801,1558,1581} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c247 : Cut (present s) (2^801 ||| 2^1650) 0 := pairCut s h eq 1650 801 472126500 (by decide +kernel)
include s h eq in
private theorem c248 : Cut (present s) (2^801 ||| 2^1743) 0 := pairCut s h eq 1743 801 474027600 (by decide +kernel)
include s h eq in
private theorem c249 : Cut (present s) (2^801 ||| 2^1746) 0 := pairCut s h eq 1746 801 474093136 (by decide +kernel)
include s h eq in
private theorem c250 : Cut (present s) (2^813 ||| 2^1569) 0 := pairCut s h eq 1569 813 201333028 (by decide +kernel)
include s h eq in
private theorem c251 : Cut (present s) (2^813 ||| 2^1581) 0 := pairCut s h eq 1581 813 786444 (by decide +kernel)
include s h eq in
private theorem c252 : Cut (present s) (2^813 ||| 2^1743) 0 := pairCut s h eq 1743 813 134485584 (by decide +kernel)
include s h eq in
private theorem c253 : Cut (present s) (2^813 ||| 2^1746) 0 := pairCut s h eq 1746 813 134485584 (by decide +kernel)
include s h eq in
private theorem c254 : Cut (present s) (2^815 ||| 2^894) 0 := pairCut s h eq 815 894 338433324 (by decide +kernel)
include s h eq in
private theorem c255 : Cut (present s) (2^894 ||| 2^896) 0 := pairCut s h eq 896 894 18874656 (by decide +kernel)
include s h eq in
private theorem c256 : Cut (present s) (2^894 ||| 2^989) 0 := pairCut s h eq 989 894 83891281 (by decide +kernel)
include s h eq in
private theorem c257 : Cut (present s) (2^894 ||| 2^1569) 0 := pairCut s h eq 1569 894 201333028 (by decide +kernel)
include s h eq in
private theorem c258 : Cut (present s) (2^557 ||| 2^1558) 0 := pairCut s h eq 557 1558 276303992 (by decide +kernel)
include s h eq in
private theorem c259 : Cut (present s) (2^803 ||| 2^1558 ||| 2^1581) 0 := manyCut s h eq {803,1558,1581} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c260 : Cut (present s) (2^894 ||| 2^1650) 0 := pairCut s h eq 1650 894 69213220 (by decide +kernel)
include s h eq in
private theorem c261 : Cut (present s) (2^803 ||| 2^1652) 0 := pairCut s h eq 1652 803 472126500 (by decide +kernel)
include s h eq in
private theorem c262 : Cut (present s) (2^802 ||| 2^803 ||| 2^894) 0 := manyCut s h eq {802,803,894} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c263 : Cut (present s) (2^509 ||| 2^1743) 0 := pairCut s h eq 509 1743 337975888 (by decide +kernel)
include s h eq in
private theorem c264 : Cut (present s) (2^1743 ||| 2^1745) 0 := pairCut s h eq 1745 1743 37749312 (by decide +kernel)
include s h eq in
private theorem c265 : Cut (present s) (2^1743 ||| 2^1832) 0 := pairCut s h eq 1832 1743 37749312 (by decide +kernel)
include s h eq in
private theorem c266 : Cut (present s) (2^1743 ||| 2^1844) 0 := pairCut s h eq 1844 1743 37749312 (by decide +kernel)
include s h eq in
private theorem c267 : Cut (present s) (2^507 ||| 2^1743) 0 := pairCut s h eq 507 1743 337975888 (by decide +kernel)
include s h eq in
private theorem c268 : Cut (present s) (2^513 ||| 2^1743) 0 := pairCut s h eq 513 1743 404821130 (by decide +kernel)
include s h eq in
private theorem c269 : Cut (present s) (2^814 ||| 2^1743) 0 := pairCut s h eq 814 1743 67377744 (by decide +kernel)
include s h eq in
private theorem c270 : Cut (present s) (2^448 ||| 2^832 ||| 2^1558 ||| 2^1743) 0 := manyCut s h eq {448,832,1558,1743} {0,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c271 : Cut (present s) (2^835 ||| 2^1743) 0 := pairCut s h eq 835 1743 458233889 (by decide +kernel)
include s h eq in
private theorem c272 : Cut (present s) (2^894 ||| 2^895) 0 := pairCut s h eq 895 894 18874656 (by decide +kernel)
include s h eq in
private theorem c273 : Cut (present s) (2^898 ||| 2^1743) 0 := pairCut s h eq 898 1743 337975888 (by decide +kernel)
include s h eq in
private theorem c274 : Cut (present s) (2^919 ||| 2^1743) 0 := pairCut s h eq 919 1743 391124272 (by decide +kernel)
include s h eq in
private theorem c275 : Cut (present s) (2^976 ||| 2^1743) 0 := pairCut s h eq 976 1743 337974597 (by decide +kernel)
include s h eq in
private theorem c276 : Cut (present s) (2^894 ||| 2^1063) 0 := pairCut s h eq 1063 894 18874656 (by decide +kernel)
include s h eq in
private theorem c277 : Cut (present s) (2^815 ||| 2^1281) 0 := pairCut s h eq 815 1281 338433324 (by decide +kernel)
include s h eq in
private theorem c278 : Cut (present s) (2^827 ||| 2^1281) 0 := pairCut s h eq 827 1281 83892268 (by decide +kernel)
include s h eq in
private theorem c279 : Cut (present s) (2^1281 ||| 2^1569) 0 := pairCut s h eq 1569 1281 201333028 (by decide +kernel)
include s h eq in
private theorem c280 : Cut (present s) (2^1281 ||| 2^1581) 0 := pairCut s h eq 1581 1281 67640364 (by decide +kernel)
include s h eq in
private theorem c281 : Cut (present s) (2^1281 ||| 2^1650) 0 := pairCut s h eq 1650 1281 69213220 (by decide +kernel)
include s h eq in
private theorem c282 : Cut (present s) (2^1281 ||| 2^1743) 0 := pairCut s h eq 1743 1281 337712720 (by decide +kernel)
include s h eq in
private theorem c283 : Cut (present s) (2^1281 ||| 2^1746) 0 := pairCut s h eq 1746 1281 344594000 (by decide +kernel)
include s h eq in
private theorem c284 : Cut (present s) (2^813 ||| 2^1570) 0 := pairCut s h eq 813 1570 201332004 (by decide +kernel)
include s h eq in
private theorem c285 : Cut (present s) (2^825 ||| 2^1570) 0 := pairCut s h eq 825 1570 469964112 (by decide +kernel)
include s h eq in
private theorem c286 : Cut (present s) (2^1281 ||| 2^1570) 0 := pairCut s h eq 1281 1570 411702564 (by decide +kernel)
include s h eq in
private theorem c287 : Cut (present s) (2^815 ||| 2^1570) 0 := pairCut s h eq 815 1570 201332004 (by decide +kernel)
include s h eq in
private theorem c288 : Cut (present s) (2^827 ||| 2^1570) 0 := pairCut s h eq 827 1570 469964112 (by decide +kernel)
include s h eq in
private theorem c289 : Cut (present s) (2^1569 ||| 2^1570) 0 := pairCut s h eq 1569 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c290 : Cut (present s) (2^1570 ||| 2^1581) 0 := pairCut s h eq 1581 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c291 : Cut (present s) (2^1570 ||| 2^1650) 0 := pairCut s h eq 1650 1570 100668452 (by decide +kernel)
include s h eq in
private theorem c292 : Cut (present s) (2^1570 ||| 2^1571) 0 := pairCut s h eq 1571 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c293 : Cut (present s) (2^1570 ||| 2^1583) 0 := pairCut s h eq 1583 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c294 : Cut (present s) (2^1570 ||| 2^1652) 0 := pairCut s h eq 1652 1570 167777316 (by decide +kernel)
include s h eq in
private theorem c295 : Cut (present s) (2^1570 ||| 2^1664) 0 := pairCut s h eq 1664 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c296 : Cut (present s) (2^1570 ||| 2^1667) 0 := pairCut s h eq 1667 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c297 : Cut (present s) (2^989 ||| 2^1570) 0 := pairCut s h eq 989 1570 441980240 (by decide +kernel)
include s h eq in
private theorem c298 : Cut (present s) (2^801 ||| 2^1557 ||| 2^1570) 0 := manyCut s h eq {801,1557,1570} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c299 : Cut (present s) (2^803 ||| 2^1557 ||| 2^1570) 0 := manyCut s h eq {803,1557,1570} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c300 : Cut (present s) (2^803 ||| 2^1559 ||| 2^1570) 0 := manyCut s h eq {803,1559,1570} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c301 : Cut (present s) (2^557 ||| 2^1651) 0 := pairCut s h eq 557 1651 338433112 (by decide +kernel)
include s h eq in
private theorem c302 : Cut (present s) (2^1557 ||| 2^1651) 0 := pairCut s h eq 1557 1651 274206808 (by decide +kernel)
include s h eq in
private theorem c303 : Cut (present s) (2^1569 ||| 2^1651) 0 := pairCut s h eq 1569 1651 100669476 (by decide +kernel)
include s h eq in
private theorem c304 : Cut (present s) (2^1650 ||| 2^1651) 0 := pairCut s h eq 1650 1651 2359332 (by decide +kernel)
include s h eq in
private theorem c305 : Cut (present s) (2^1559 ||| 2^1651) 0 := pairCut s h eq 1559 1651 274206808 (by decide +kernel)
include s h eq in
private theorem c306 : Cut (present s) (2^1571 ||| 2^1651) 0 := pairCut s h eq 1571 1651 167778340 (by decide +kernel)
include s h eq in
private theorem c307 : Cut (present s) (2^1651 ||| 2^1652) 0 := pairCut s h eq 1652 1651 2359332 (by decide +kernel)
include s h eq in
private theorem c308 : Cut (present s) (2^802 ||| 2^1651) 0 := pairCut s h eq 802 1651 472127524 (by decide +kernel)
include s h eq in
private theorem c309 : Cut (present s) (2^814 ||| 2^1651) 0 := pairCut s h eq 814 1651 67378212 (by decide +kernel)
include s h eq in
private theorem c310 : Cut (present s) (2^825 ||| 2^1581) 0 := pairCut s h eq 825 1581 201332048 (by decide +kernel)
include s h eq in
private theorem c311 : Cut (present s) (2^815 ||| 2^1581) 0 := pairCut s h eq 815 1581 786444 (by decide +kernel)
include s h eq in
private theorem c312 : Cut (present s) (2^1571 ||| 2^1581) 0 := pairCut s h eq 1571 1581 34079240 (by decide +kernel)
include s h eq in
private theorem c313 : Cut (present s) (2^1581 ||| 2^1583) 0 := pairCut s h eq 1583 1581 786444 (by decide +kernel)
include s h eq in
private theorem c314 : Cut (present s) (2^1581 ||| 2^1664) 0 := pairCut s h eq 1664 1581 34079240 (by decide +kernel)
include s h eq in
private theorem c315 : Cut (present s) (2^1581 ||| 2^1667) 0 := pairCut s h eq 1667 1581 34079240 (by decide +kernel)
include s h eq in
private theorem c316 : Cut (present s) (2^1581 ||| 2^1651 ||| 2^1745) 0 := manyCut s h eq {1581,1651,1745} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c317 : Cut (present s) (2^1651 ||| 2^1844) 0 := pairCut s h eq 1844 1651 2359332 (by decide +kernel)
include s h eq in
private theorem c318 : Cut (present s) (2^441 ||| 2^1581) 0 := pairCut s h eq 441 1581 335747116 (by decide +kernel)
include s h eq in
private theorem c319 : Cut (present s) (2^801 ||| 2^1832) 0 := pairCut s h eq 801 1832 402856528 (by decide +kernel)
include s h eq in
private theorem c320 : Cut (present s) (2^813 ||| 2^1832) 0 := pairCut s h eq 813 1832 402855180 (by decide +kernel)
include s h eq in
private theorem c321 : Cut (present s) (2^894 ||| 2^1832) 0 := pairCut s h eq 894 1832 409082448 (by decide +kernel)
include s h eq in
private theorem c322 : Cut (present s) (2^1281 ||| 2^1832) 0 := pairCut s h eq 1281 1832 69212752 (by decide +kernel)
include s h eq in
private theorem c323 : Cut (present s) (2^815 ||| 2^1743) 0 := pairCut s h eq 815 1743 67377744 (by decide +kernel)
include s h eq in
private theorem c324 : Cut (present s) (2^1583 ||| 2^1651 ||| 2^1743) 0 := manyCut s h eq {1583,1651,1743} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c325 : Cut (present s) (2^825 ||| 2^1559) 0 := pairCut s h eq 1559 825 469965136 (by decide +kernel)
include s h eq in
private theorem c326 : Cut (present s) (2^825 ||| 2^1571) 0 := pairCut s h eq 1571 825 469965136 (by decide +kernel)
include s h eq in
private theorem c327 : Cut (present s) (2^825 ||| 2^1667) 0 := pairCut s h eq 1667 825 469965136 (by decide +kernel)
include s h eq in
private theorem c328 : Cut (present s) (2^825 ||| 2^1844) 0 := pairCut s h eq 1844 825 83891300 (by decide +kernel)
include s h eq in
private theorem c329 : Cut (present s) (2^825 ||| 2^826) 0 := pairCut s h eq 826 825 271323180 (by decide +kernel)
include s h eq in
private theorem c330 : Cut (present s) (2^825 ||| 2^832) 0 := pairCut s h eq 832 825 17826064 (by decide +kernel)
include s h eq in
private theorem c331 : Cut (present s) (2^825 ||| 2^838) 0 := pairCut s h eq 838 825 17826064 (by decide +kernel)
include s h eq in
private theorem c332 : Cut (present s) (2^895 ||| 2^1651) 0 := pairCut s h eq 895 1651 136322084 (by decide +kernel)
include s h eq in
private theorem c333 : Cut (present s) (2^988 ||| 2^1664) 0 := pairCut s h eq 988 1664 374871121 (by decide +kernel)
include s h eq in
private theorem c334 : Cut (present s) (2^1063 ||| 2^1664) 0 := pairCut s h eq 1063 1664 341973528 (by decide +kernel)
include s h eq in
private theorem c335 : Cut (present s) (2^894 ||| 2^1651 ||| 2^1664) 0 := manyCut s h eq {894,1651,1664} {0,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c336 : Cut (present s) (2^533 ||| 2^1667) 0 := pairCut s h eq 533 1667 337714209 (by decide +kernel)
include s h eq in
private theorem c337 : Cut (present s) (2^539 ||| 2^1667) 0 := pairCut s h eq 539 1667 335748129 (by decide +kernel)
include s h eq in
private theorem c338 : Cut (present s) (2^453 ||| 2^536) 0 := pairCut s h eq 453 536 8519810 (by decide +kernel)
include s h eq in
private theorem c339 : Cut (present s) (2^448 ||| 2^531 ||| 2^536) 0 := manyCut s h eq {448,531,536} {4} {0} 0 (by decide +kernel)
include s h eq in
private theorem c340 : Cut (present s) (2^534 ||| 2^536) 0 := pairCut s h eq 534 536 8519810 (by decide +kernel)
include s h eq in
private theorem c341 : Cut (present s) (2^536 ||| 2^537) 0 := pairCut s h eq 537 536 8519810 (by decide +kernel)
include s h eq in
private theorem c342 : Cut (present s) (2^591 ||| 2^1743) 0 := pairCut s h eq 591 1743 71310337 (by decide +kernel)
include s h eq in
private theorem c343 : Cut (present s) (2^696 ||| 2^894) 0 := pairCut s h eq 696 894 201336341 (by decide +kernel)
include s h eq in
private theorem c344 : Cut (present s) (2^894 ||| 2^1746) 0 := pairCut s h eq 894 1746 474094160 (by decide +kernel)
include s h eq in
private theorem c345 : Cut (present s) (2^1583 ||| 2^1651 ||| 2^1746) 0 := manyCut s h eq {1583,1651,1746} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c346 : Cut (present s) (2^825 ||| 2^1651 ||| 2^1664 ||| 2^1746) 0 := manyCut s h eq {825,1651,1664,1746} {0,4} {1} 1 (by decide +kernel)
include s h eq in
private theorem c347 : Cut (present s) (2^1745 ||| 2^1746) 0 := pairCut s h eq 1745 1746 37749312 (by decide +kernel)
include s h eq in
private theorem c348 : Cut (present s) (2^1746 ||| 2^1832) 0 := pairCut s h eq 1832 1746 4325442 (by decide +kernel)
include s h eq in
private theorem c349 : Cut (present s) (2^813 ||| 2^1744) 0 := pairCut s h eq 813 1744 67377744 (by decide +kernel)
include s h eq in
private theorem c350 : Cut (present s) (2^1281 ||| 2^1744) 0 := pairCut s h eq 1281 1744 67377744 (by decide +kernel)
include s h eq in
private theorem c351 : Cut (present s) (2^815 ||| 2^1744) 0 := pairCut s h eq 815 1744 67377744 (by decide +kernel)
include s h eq in
private theorem c352 : Cut (present s) (2^509 ||| 2^1744) 0 := pairCut s h eq 509 1744 337975888 (by decide +kernel)
include s h eq in
private theorem c353 : Cut (present s) (2^507 ||| 2^1744) 0 := pairCut s h eq 507 1744 337975888 (by decide +kernel)
include s h eq in
private theorem c354 : Cut (present s) (2^513 ||| 2^1744) 0 := pairCut s h eq 513 1744 404821130 (by decide +kernel)
include s h eq in
private theorem c355 : Cut (present s) (2^802 ||| 2^1744) 0 := pairCut s h eq 802 1744 474028624 (by decide +kernel)
include s h eq in
private theorem c356 : Cut (present s) (2^814 ||| 2^1744) 0 := pairCut s h eq 814 1744 67377744 (by decide +kernel)
include s h eq in
private theorem c357 : Cut (present s) (2^835 ||| 2^1744) 0 := pairCut s h eq 835 1744 508565537 (by decide +kernel)
include s h eq in
private theorem c358 : Cut (present s) (2^557 ||| 2^1744) 0 := pairCut s h eq 557 1744 374871096 (by decide +kernel)
include s h eq in
private theorem c359 : Cut (present s) (2^531 ||| 2^533) 0 := pairCut s h eq 531 533 337714177 (by decide +kernel)
include s h eq in
private theorem c360 : Cut (present s) (2^448 ||| 2^533 ||| 2^534) 0 := manyCut s h eq {448,533,534} {4} {0} 0 (by decide +kernel)
include s h eq in
private theorem c361 : Cut (present s) (2^533 ||| 2^537) 0 := pairCut s h eq 537 533 338762785 (by decide +kernel)
include s h eq in
private theorem c362 : Cut (present s) (2^591 ||| 2^1744) 0 := pairCut s h eq 591 1744 71310401 (by decide +kernel)
include s h eq in
private theorem c363 : Cut (present s) (2^801 ||| 2^1281) 0 := pairCut s h eq 1281 801 4294967296 (by decide +kernel)
include s h eq in
private theorem c364 : Cut (present s) (2^603 ||| 2^827) 0 := pairCut s h eq 827 603 71309512 (by decide +kernel)
include s h eq in
private theorem c365 : Cut (present s) (2^696 ||| 2^827) 0 := pairCut s h eq 827 696 71309452 (by decide +kernel)
include s h eq in
private theorem c366 : Cut (present s) (2^696 ||| 2^1557) 0 := pairCut s h eq 1557 696 276303992 (by decide +kernel)
include s h eq in
private theorem c367 : Cut (present s) (2^898 ||| 2^1744) 0 := pairCut s h eq 898 1744 337975888 (by decide +kernel)
include s h eq in
private theorem c368 : Cut (present s) (2^539 ||| 2^1581) 0 := pairCut s h eq 1581 539 402855436 (by decide +kernel)
include s h eq in
private theorem c369 : Cut (present s) (2^825 ||| 2^1557) 0 := pairCut s h eq 1557 825 201333072 (by decide +kernel)
include s h eq in
private theorem c370 : Cut (present s) (2^1743 ||| 2^1744) 0 := pairCut s h eq 1743 1744 37749312 (by decide +kernel)
include s h eq in
private theorem c371 : Cut (present s) (2^1744 ||| 2^1746) 0 := pairCut s h eq 1746 1744 37749312 (by decide +kernel)
include s h eq in
private theorem c372 : Cut (present s) (2^1559 ||| 2^1650) 0 := pairCut s h eq 1559 1650 274206808 (by decide +kernel)
include s h eq in
private theorem c373 : Cut (present s) (2^1571 ||| 2^1650) 0 := pairCut s h eq 1571 1650 167778340 (by decide +kernel)
include s h eq in
private theorem c374 : Cut (present s) (2^1583 ||| 2^1650 ||| 2^1744) 0 := manyCut s h eq {1583,1650,1744} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c375 : Cut (present s) (2^1650 ||| 2^1652) 0 := pairCut s h eq 1652 1650 2359332 (by decide +kernel)
include s h eq in
private theorem c376 : Cut (present s) (2^1744 ||| 2^1745) 0 := pairCut s h eq 1745 1744 37749312 (by decide +kernel)
include s h eq in
private theorem c377 : Cut (present s) (2^1744 ||| 2^1832) 0 := pairCut s h eq 1832 1744 37749312 (by decide +kernel)
include s h eq in
private theorem c378 : Cut (present s) (2^1650 ||| 2^1844) 0 := pairCut s h eq 1844 1650 2359332 (by decide +kernel)
include s h eq in
private theorem c379 : Cut (present s) (2^895 ||| 2^1650 ||| 2^1664) 0 := manyCut s h eq {895,1650,1664} {0,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c380 : Cut (present s) (2^557 ||| 2^1557) 0 := pairCut s h eq 557 1557 276303992 (by decide +kernel)
include s h eq in
private theorem c381 : Cut (present s) (2^1557 ||| 2^1559) 0 := pairCut s h eq 1559 1557 274206808 (by decide +kernel)
include s h eq in
private theorem c382 : Cut (present s) (2^803 ||| 2^1557 ||| 2^1571) 0 := manyCut s h eq {803,1557,1571} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c383 : Cut (present s) (2^803 ||| 2^1557 ||| 2^1583) 0 := manyCut s h eq {803,1557,1583} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c384 : Cut (present s) (2^1557 ||| 2^1652) 0 := pairCut s h eq 1652 1557 274206808 (by decide +kernel)
include s h eq in
private theorem c385 : Cut (present s) (2^1557 ||| 2^1667 ||| 2^1744) 0 := manyCut s h eq {1557,1667,1744} {0} {2} 0 (by decide +kernel)
include s h eq in
private theorem c386 : Cut (present s) (2^803 ||| 2^1844) 0 := pairCut s h eq 1844 803 83891300 (by decide +kernel)
include s h eq in
private theorem c387 : Cut (present s) (2^448 ||| 2^832 ||| 2^1557 ||| 2^1744) 0 := manyCut s h eq {448,832,1557,1744} {0,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c388 : Cut (present s) (2^448 ||| 2^838 ||| 2^1557 ||| 2^1744) 0 := manyCut s h eq {448,838,1557,1744} {0,2} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c389 : Cut (present s) (2^976 ||| 2^1744) 0 := pairCut s h eq 976 1744 337974597 (by decide +kernel)
include s h eq in
private theorem c390 : Cut (present s) (2^1063 ||| 2^1557) 0 := pairCut s h eq 1063 1557 335746400 (by decide +kernel)
include s h eq in
private theorem c391 : Cut (present s) (2^803 ||| 2^1559 ||| 2^1581) 0 := manyCut s h eq {803,1559,1581} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c392 : Cut (present s) (2^449 ||| 2^827) 0 := pairCut s h eq 449 827 201331852 (by decide +kernel)
include s h eq in
private theorem c393 : Cut (present s) (2^827 ||| 2^1557) 0 := pairCut s h eq 1557 827 469965136 (by decide +kernel)
include s h eq in
private theorem c394 : Cut (present s) (2^827 ||| 2^1569) 0 := pairCut s h eq 1569 827 469965136 (by decide +kernel)
include s h eq in
private theorem c395 : Cut (present s) (2^827 ||| 2^1559) 0 := pairCut s h eq 1559 827 201333072 (by decide +kernel)
include s h eq in
private theorem c396 : Cut (present s) (2^827 ||| 2^1571) 0 := pairCut s h eq 1571 827 201333072 (by decide +kernel)
include s h eq in
private theorem c397 : Cut (present s) (2^827 ||| 2^1583) 0 := pairCut s h eq 1583 827 201331756 (by decide +kernel)
include s h eq in
private theorem c398 : Cut (present s) (2^826 ||| 2^827) 0 := pairCut s h eq 826 827 271323180 (by decide +kernel)
include s h eq in
private theorem c399 : Cut (present s) (2^827 ||| 2^832) 0 := pairCut s h eq 832 827 17826064 (by decide +kernel)
include s h eq in
private theorem c400 : Cut (present s) (2^827 ||| 2^838) 0 := pairCut s h eq 838 827 17826064 (by decide +kernel)
include s h eq in
private theorem c401 : Cut (present s) (2^894 ||| 2^988) 0 := pairCut s h eq 988 894 151000145 (by decide +kernel)
include s h eq in
private theorem c402 : Cut (present s) (2^508 ||| 2^1281) 0 := pairCut s h eq 1281 508 8913032 (by decide +kernel)
include s h eq in
private theorem c403 : Cut (present s) (2^508 ||| 2^1582) 0 := pairCut s h eq 1582 508 67640460 (by decide +kernel)
include s h eq in
private theorem c404 : Cut (present s) (2^508 ||| 2^1744) 0 := pairCut s h eq 1744 508 337712720 (by decide +kernel)
include s h eq in
private theorem c405 : Cut (present s) (2^508 ||| 2^1743) 0 := pairCut s h eq 1743 508 337712720 (by decide +kernel)
include s h eq in
private theorem c406 : Cut (present s) (2^508 ||| 2^801 ||| 2^815) 0 := manyCut s h eq {508,801,815} {4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c407 : Cut (present s) (2^532 ||| 2^815) 0 := pairCut s h eq 815 532 75502860 (by decide +kernel)
include s h eq in
private theorem c408 : Cut (present s) (2^532 ||| 2^1582) 0 := pairCut s h eq 1582 532 75503116 (by decide +kernel)
include s h eq in
private theorem c409 : Cut (present s) (2^532 ||| 2^533) 0 := pairCut s h eq 533 532 337714177 (by decide +kernel)
include s h eq in
private theorem c410 : Cut (present s) (2^532 ||| 2^539) 0 := pairCut s h eq 539 532 338762785 (by decide +kernel)
include s h eq in
private theorem c411 : Cut (present s) (2^441 ||| 2^532) 0 := pairCut s h eq 441 532 201331778 (by decide +kernel)
include s h eq in
private theorem c412 : Cut (present s) (2^447 ||| 2^449) 0 := pairCut s h eq 447 449 8650884 (by decide +kernel)
include s h eq in
private theorem c413 : Cut (present s) (2^449 ||| 2^453) 0 := pairCut s h eq 453 449 8650884 (by decide +kernel)
include s h eq in
private theorem c414 : Cut (present s) (2^531 ||| 2^532) 0 := pairCut s h eq 531 532 337714177 (by decide +kernel)
include s h eq in
private theorem c415 : Cut (present s) (2^449 ||| 2^532 ||| 2^534) 0 := manyCut s h eq {449,532,534} {4} {0} 0 (by decide +kernel)
include s h eq in
private theorem c416 : Cut (present s) (2^532 ||| 2^537) 0 := pairCut s h eq 537 532 338762785 (by decide +kernel)
include s h eq in
private theorem c417 : Cut (present s) (2^801 ||| 2^803 ||| 2^1557) 0 := manyCut s h eq {801,803,1557} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c418 : Cut (present s) (2^801 ||| 2^803 ||| 2^1581) 0 := manyCut s h eq {801,803,1581} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c419 : Cut (present s) (2^813 ||| 2^1582) 0 := pairCut s h eq 1582 813 786444 (by decide +kernel)
include s h eq in
private theorem c420 : Cut (present s) (2^896 ||| 2^1571) 0 := pairCut s h eq 1571 896 201333028 (by decide +kernel)
include s h eq in
private theorem c421 : Cut (present s) (2^896 ||| 2^1652) 0 := pairCut s h eq 1652 896 69213220 (by decide +kernel)
include s h eq in
private theorem c422 : Cut (present s) (2^989 ||| 2^1582) 0 := pairCut s h eq 1582 989 67639632 (by decide +kernel)
include s h eq in
private theorem c423 : Cut (present s) (2^989 ||| 2^1569) 0 := pairCut s h eq 1569 989 374872400 (by decide +kernel)
include s h eq in
private theorem c424 : Cut (present s) (2^989 ||| 2^1581) 0 := pairCut s h eq 1581 989 67639632 (by decide +kernel)
include s h eq in
private theorem c425 : Cut (present s) (2^989 ||| 2^1559) 0 := pairCut s h eq 1559 989 474028120 (by decide +kernel)
include s h eq in
private theorem c426 : Cut (present s) (2^989 ||| 2^1571) 0 := pairCut s h eq 1571 989 201333072 (by decide +kernel)
include s h eq in
private theorem c427 : Cut (present s) (2^989 ||| 2^1583) 0 := pairCut s h eq 1583 989 67639632 (by decide +kernel)
include s h eq in
private theorem c428 : Cut (present s) (2^447 ||| 2^532 ||| 2^536) 0 := manyCut s h eq {447,532,536} {4} {0} 0 (by decide +kernel)
include s h eq in
private theorem c429 : Cut (present s) (2^591 ||| 2^1581) 0 := pairCut s h eq 1581 591 402855448 (by decide +kernel)
include s h eq in
private theorem c430 : Cut (present s) (2^603 ||| 2^1558) 0 := pairCut s h eq 1558 603 402856024 (by decide +kernel)
include s h eq in
private theorem c431 : Cut (present s) (2^603 ||| 2^1557) 0 := pairCut s h eq 1557 603 402856024 (by decide +kernel)
include s h eq in
private theorem c432 : Cut (present s) (2^696 ||| 2^1558) 0 := pairCut s h eq 1558 696 276303992 (by decide +kernel)
include s h eq in
private theorem c433 : Cut (present s) (2^535 ||| 2^1281) 0 := pairCut s h eq 1281 535 8519810 (by decide +kernel)
include s h eq in
private theorem c434 : Cut (present s) (2^535 ||| 2^815) 0 := pairCut s h eq 815 535 75502860 (by decide +kernel)
include s h eq in
private theorem c435 : Cut (present s) (2^535 ||| 2^1582) 0 := pairCut s h eq 1582 535 75503116 (by decide +kernel)
include s h eq in
private theorem c436 : Cut (present s) (2^535 ||| 2^536) 0 := pairCut s h eq 536 535 8519810 (by decide +kernel)
include s h eq in
private theorem c437 : Cut (present s) (2^535 ||| 2^539) 0 := pairCut s h eq 539 535 8519810 (by decide +kernel)
include s h eq in
private theorem c438 : Cut (present s) (2^441 ||| 2^535) 0 := pairCut s h eq 441 535 8519810 (by decide +kernel)
include s h eq in
private theorem c439 : Cut (present s) (2^453 ||| 2^535) 0 := pairCut s h eq 453 535 8519810 (by decide +kernel)
include s h eq in
private theorem c440 : Cut (present s) (2^534 ||| 2^535) 0 := pairCut s h eq 534 535 8519810 (by decide +kernel)
include s h eq in
private theorem c441 : Cut (present s) (2^535 ||| 2^537) 0 := pairCut s h eq 537 535 8519810 (by decide +kernel)
include s h eq in
private theorem c442 : Cut (present s) (2^801 ||| 2^802 ||| 2^1557) 0 := manyCut s h eq {801,802,1557} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c443 : Cut (present s) (2^801 ||| 2^814 ||| 2^1557) 0 := manyCut s h eq {801,814,1557} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c444 : Cut (present s) (2^1744 ||| 2^1844) 0 := pairCut s h eq 1844 1744 37749312 (by decide +kernel)
include s h eq in
private theorem c445 : Cut (present s) (2^449 ||| 2^531 ||| 2^535) 0 := manyCut s h eq {449,531,535} {4} {0} 0 (by decide +kernel)
include s h eq in
private theorem c446 : Cut (present s) (2^447 ||| 2^533 ||| 2^535) 0 := manyCut s h eq {447,533,535} {4} {0} 0 (by decide +kernel)
include s h eq in
private theorem c447 : Cut (present s) (2^895 ||| 2^989) 0 := pairCut s h eq 895 989 151001169 (by decide +kernel)
include s h eq in
private theorem c448 : Cut (present s) (2^919 ||| 2^1744) 0 := pairCut s h eq 919 1744 391124272 (by decide +kernel)
include s h eq in
private theorem c449 : Cut (present s) (2^801 ||| 2^1559 ||| 2^1569) 0 := manyCut s h eq {801,1559,1569} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c450 : Cut (present s) (2^1569 ||| 2^1571) 0 := pairCut s h eq 1571 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c451 : Cut (present s) (2^1569 ||| 2^1583) 0 := pairCut s h eq 1583 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c452 : Cut (present s) (2^1569 ||| 2^1652) 0 := pairCut s h eq 1652 1569 167777316 (by decide +kernel)
include s h eq in
private theorem c453 : Cut (present s) (2^1569 ||| 2^1664) 0 := pairCut s h eq 1664 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c454 : Cut (present s) (2^1569 ||| 2^1667) 0 := pairCut s h eq 1667 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c455 : Cut (present s) (2^1581 ||| 2^1582) 0 := pairCut s h eq 1582 1581 786444 (by decide +kernel)
include s h eq in
private theorem c456 : Cut (present s) (2^801 ||| 2^1559 ||| 2^1581) 0 := manyCut s h eq {801,1559,1581} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c457 : Cut (present s) (2^896 ||| 2^1844) 0 := pairCut s h eq 1844 896 69213476 (by decide +kernel)
include s h eq in
private theorem c458 : Cut (present s) (2^895 ||| 2^896) 0 := pairCut s h eq 895 896 18874656 (by decide +kernel)
include s h eq in
private theorem c459 : Cut (present s) (2^898 ||| 2^1651) 0 := pairCut s h eq 898 1651 69213220 (by decide +kernel)
include s h eq in
private theorem c460 : Cut (present s) (2^976 ||| 2^1651) 0 := pairCut s h eq 976 1651 337974593 (by decide +kernel)
include s h eq in
private theorem c461 : Cut (present s) (2^988 ||| 2^1744) 0 := pairCut s h eq 988 1744 71310401 (by decide +kernel)
include s h eq in
private theorem c462 : Cut (present s) (2^603 ||| 2^1743) 0 := pairCut s h eq 603 1743 71310401 (by decide +kernel)
include s h eq in
private theorem c463 : Cut (present s) (2^538 ||| 2^1281) 0 := pairCut s h eq 1281 538 8519810 (by decide +kernel)
include s h eq in
private theorem c464 : Cut (present s) (2^538 ||| 2^815) 0 := pairCut s h eq 815 538 75502860 (by decide +kernel)
include s h eq in
private theorem c465 : Cut (present s) (2^538 ||| 2^1582) 0 := pairCut s h eq 1582 538 75503116 (by decide +kernel)
include s h eq in
private theorem c466 : Cut (present s) (2^533 ||| 2^538) 0 := pairCut s h eq 533 538 337714209 (by decide +kernel)
include s h eq in
private theorem c467 : Cut (present s) (2^536 ||| 2^538) 0 := pairCut s h eq 536 538 8519810 (by decide +kernel)
include s h eq in
private theorem c468 : Cut (present s) (2^538 ||| 2^539) 0 := pairCut s h eq 539 538 271781939 (by decide +kernel)
include s h eq in
private theorem c469 : Cut (present s) (2^538 ||| 2^1581) 0 := pairCut s h eq 1581 538 402855436 (by decide +kernel)
include s h eq in
private theorem c470 : Cut (present s) (2^441 ||| 2^538) 0 := pairCut s h eq 441 538 8519810 (by decide +kernel)
include s h eq in
private theorem c471 : Cut (present s) (2^453 ||| 2^538) 0 := pairCut s h eq 453 538 8519810 (by decide +kernel)
include s h eq in
private theorem c472 : Cut (present s) (2^531 ||| 2^538) 0 := pairCut s h eq 531 538 337714209 (by decide +kernel)
include s h eq in
private theorem c473 : Cut (present s) (2^534 ||| 2^538) 0 := pairCut s h eq 534 538 8519810 (by decide +kernel)
include s h eq in
private theorem c474 : Cut (present s) (2^537 ||| 2^538) 0 := pairCut s h eq 537 538 271781939 (by decide +kernel)
include s h eq in
private theorem c475 : Cut (present s) (2^538 ||| 2^826) 0 := pairCut s h eq 826 538 336796738 (by decide +kernel)
include s h eq in
private theorem c476 : Cut (present s) (2^538 ||| 2^832) 0 := pairCut s h eq 832 538 338761922 (by decide +kernel)
include s h eq in
private theorem c477 : Cut (present s) (2^538 ||| 2^801 ||| 2^838 ||| 2^1557) 0 := manyCut s h eq {538,801,838,1557} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c478 : Cut (present s) (2^1832) (2^825) := propagate (add 789 (c76 s h eq) (add 897 (c107 s h eq) (add 807 (c79 s h eq) (add 810 (c82 s h eq) (add 2349 (c224 s h eq) (add 1233 (c146 s h eq) (add 969 (c119 s h eq) (add 843 (c85 s h eq) (add 846 (c88 s h eq) (add 993 (c128 s h eq) (add 849 (c91 s h eq) (add 987 (c124 s h eq) (add 990 (c125 s h eq) (add 891 (c104 s h eq) (add 873 (c98 s h eq) (add 801 (c319 s h eq) (add 813 (c320 s h eq) (add 894 (c321 s h eq) (add 1281 (c322 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c479 : Cut (present s) (2^801 ||| 2^815 ||| 2^1844) 0 := propagate (add 1576 (c150 s h eq) (add 1579 (c153 s h eq) (add 2350 (c225 s h eq) (add 1594 (c156 s h eq) (add 1600 (c159 s h eq) (add 1603 (c162 s h eq) (add 1606 (c165 s h eq) (add 2374 (c227 s h eq) (add 1738 (c196 s h eq) (add 2518 (c231 s h eq) (add 1747 (c198 s h eq) (add 2422 (c229 s h eq) (add 1750 (c201 s h eq) (add 1642 (c175 s h eq) (add 1648 (c178 s h eq) (add 1654 (c181 s h eq) (add 1306 (c147 s h eq) (add 541 (c34 s h eq) (add 544 (c37 s h eq) (add 676 (c61 s h eq) (add 553 (c42 s h eq) (add 1324 (c148 s h eq) (add 556 (c45 s h eq) (add 442 (c12 s h eq) (add 724 (c72 s h eq) (add 460 (c16 s h eq) (add 721 (c69 s h eq) (add 628 (c52 s h eq) (add 490 (c23 s h eq) (add 496 (c26 s h eq) (add 1744 (c444 s h eq) (add 1651 (c317 s h eq) (add 1558 (c244 s h eq) (add 1570 (c287 s h eq) (add 508 (c406 s h eq) (add 532 (c407 s h eq) (add 535 (c434 s h eq) (add 538 (c464 s h eq) (add 1582 (c7 s h) (add 448 (c1 s h) (add 0 (c233 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c480 : Cut (present s) (2^827 ||| 2^1844) (2^1746) := propagate (add 1576 (c150 s h eq) (add 1579 (c153 s h eq) (add 2350 (c225 s h eq) (add 1594 (c156 s h eq) (add 1600 (c159 s h eq) (add 1603 (c162 s h eq) (add 1606 (c165 s h eq) (add 2374 (c227 s h eq) (add 1738 (c196 s h eq) (add 2518 (c231 s h eq) (add 1747 (c198 s h eq) (add 2422 (c229 s h eq) (add 1750 (c201 s h eq) (add 1642 (c175 s h eq) (add 1648 (c178 s h eq) (add 1654 (c181 s h eq) (add 1575 (c149 s h eq) (add 1578 (c152 s h eq) (add 2349 (c224 s h eq) (add 1593 (c155 s h eq) (add 1599 (c158 s h eq) (add 1602 (c161 s h eq) (add 1605 (c164 s h eq) (add 1989 (c220 s h eq) (add 1737 (c195 s h eq) (add 2037 (c221 s h eq) (add 1749 (c200 s h eq) (add 1641 (c174 s h eq) (add 1647 (c177 s h eq) (add 1653 (c180 s h eq) (add 1744 (c444 s h eq) (add 1650 (c378 s h eq) (add 1651 (c317 s h eq) (add 1743 (c266 s h eq) (add 1558 (c240 s h eq) (add 1570 (c288 s h eq) (add 1557 (c393 s h eq) (add 1569 (c394 s h eq) (add 1582 (c7 s h) (add 1581 (c6 s h) (add 0 (c455 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c481 : Cut (present s) (2^801 ||| 2^1844) 0 := propagate (add 899 (c108 s h eq) (add 791 (c78 s h eq) (add 809 (c81 s h eq) (add 812 (c84 s h eq) (add 2351 (c226 s h eq) (add 2531 (c232 s h eq) (add 971 (c121 s h eq) (add 845 (c87 s h eq) (add 848 (c90 s h eq) (add 2387 (c228 s h eq) (add 851 (c93 s h eq) (add 2435 (c230 s h eq) (add 995 (c130 s h eq) (add 992 (c127 s h eq) (add 893 (c106 s h eq) (add 875 (c100 s h eq) (add 1576 (c150 s h eq) (add 1579 (c153 s h eq) (add 2350 (c225 s h eq) (add 1594 (c156 s h eq) (add 1600 (c159 s h eq) (add 1603 (c162 s h eq) (add 1606 (c165 s h eq) (add 2374 (c227 s h eq) (add 1738 (c196 s h eq) (add 2518 (c231 s h eq) (add 1747 (c198 s h eq) (add 2422 (c229 s h eq) (add 1750 (c201 s h eq) (add 1642 (c175 s h eq) (add 1648 (c178 s h eq) (add 1654 (c181 s h eq) (add 1575 (c149 s h eq) (add 1578 (c152 s h eq) (add 2349 (c224 s h eq) (add 1593 (c155 s h eq) (add 1599 (c158 s h eq) (add 1602 (c161 s h eq) (add 1605 (c164 s h eq) (add 1989 (c220 s h eq) (add 1737 (c195 s h eq) (add 2037 (c221 s h eq) (add 1749 (c200 s h eq) (add 1641 (c174 s h eq) (add 1647 (c177 s h eq) (add 1653 (c180 s h eq) (add 896 (c457 s h eq) (add 1744 (c444 s h eq) (add 803 (c386 s h eq) (add 1650 (c378 s h eq) (add 1651 (c317 s h eq) (add 1743 (c266 s h eq) (add 1746 (c249 s h eq) (add 815 (c479 s h eq) (add 827 (c480 s h eq) (add 989 (c5 s h) (add 1570 (c297 s h eq) (add 1582 (c422 s h eq) (add 1569 (c423 s h eq) (add 1581 (c424 s h eq) (add 1558 (c7 s h) (add 1557 (c6 s h) (add 0 (c241 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c482 : Cut (present s) (2^813 ||| 2^1844) 0 := propagate (add 1575 (c149 s h eq) (add 1578 (c152 s h eq) (add 2349 (c224 s h eq) (add 1593 (c155 s h eq) (add 1599 (c158 s h eq) (add 1602 (c161 s h eq) (add 1605 (c164 s h eq) (add 1989 (c220 s h eq) (add 1737 (c195 s h eq) (add 2037 (c221 s h eq) (add 1749 (c200 s h eq) (add 1641 (c174 s h eq) (add 1647 (c177 s h eq) (add 1653 (c180 s h eq) (add 1576 (c150 s h eq) (add 1579 (c153 s h eq) (add 2350 (c225 s h eq) (add 1594 (c156 s h eq) (add 1600 (c159 s h eq) (add 1603 (c162 s h eq) (add 1606 (c165 s h eq) (add 2374 (c227 s h eq) (add 1738 (c196 s h eq) (add 2518 (c231 s h eq) (add 1747 (c198 s h eq) (add 2422 (c229 s h eq) (add 1750 (c201 s h eq) (add 1642 (c175 s h eq) (add 1648 (c178 s h eq) (add 1654 (c181 s h eq) (add 1744 (c444 s h eq) (add 1650 (c378 s h eq) (add 1651 (c317 s h eq) (add 1743 (c266 s h eq) (add 1569 (c250 s h eq) (add 1581 (c251 s h eq) (add 1746 (c253 s h eq) (add 1570 (c284 s h eq) (add 1582 (c419 s h eq) (add 1557 (c6 s h) (add 1558 (c7 s h) (add 0 (c241 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c483 : Cut (present s) (2^894 ||| 2^1844) 0 := propagate (add 899 (c108 s h eq) (add 791 (c78 s h eq) (add 809 (c81 s h eq) (add 812 (c84 s h eq) (add 2351 (c226 s h eq) (add 2531 (c232 s h eq) (add 971 (c121 s h eq) (add 845 (c87 s h eq) (add 848 (c90 s h eq) (add 2387 (c228 s h eq) (add 851 (c93 s h eq) (add 2435 (c230 s h eq) (add 995 (c130 s h eq) (add 992 (c127 s h eq) (add 893 (c106 s h eq) (add 875 (c100 s h eq) (add 896 (c457 s h eq) (add 803 (c386 s h eq) (add 815 (c254 s h eq) (add 989 (c256 s h eq) (add 1746 (c344 s h eq) (add 827 (c5 s h) (add 0 (c480 s h eq) (nil (present s))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c484 : Cut (present s) (2^1844) 0 := propagate (add 789 (c76 s h eq) (add 897 (c107 s h eq) (add 807 (c79 s h eq) (add 810 (c82 s h eq) (add 1233 (c146 s h eq) (add 969 (c119 s h eq) (add 843 (c85 s h eq) (add 846 (c88 s h eq) (add 993 (c128 s h eq) (add 849 (c91 s h eq) (add 987 (c124 s h eq) (add 990 (c125 s h eq) (add 891 (c104 s h eq) (add 873 (c98 s h eq) (add 899 (c108 s h eq) (add 791 (c78 s h eq) (add 809 (c81 s h eq) (add 812 (c84 s h eq) (add 2351 (c226 s h eq) (add 2531 (c232 s h eq) (add 971 (c121 s h eq) (add 845 (c87 s h eq) (add 848 (c90 s h eq) (add 2387 (c228 s h eq) (add 851 (c93 s h eq) (add 2435 (c230 s h eq) (add 995 (c130 s h eq) (add 992 (c127 s h eq) (add 893 (c106 s h eq) (add 875 (c100 s h eq) (add 1575 (c149 s h eq) (add 1578 (c152 s h eq) (add 2349 (c224 s h eq) (add 1593 (c155 s h eq) (add 1599 (c158 s h eq) (add 1602 (c161 s h eq) (add 1605 (c164 s h eq) (add 1989 (c220 s h eq) (add 1737 (c195 s h eq) (add 2037 (c221 s h eq) (add 1749 (c200 s h eq) (add 1641 (c174 s h eq) (add 1647 (c177 s h eq) (add 1653 (c180 s h eq) (add 1576 (c150 s h eq) (add 1579 (c153 s h eq) (add 2350 (c225 s h eq) (add 1594 (c156 s h eq) (add 1600 (c159 s h eq) (add 1603 (c162 s h eq) (add 1606 (c165 s h eq) (add 2374 (c227 s h eq) (add 1738 (c196 s h eq) (add 2518 (c231 s h eq) (add 1747 (c198 s h eq) (add 2422 (c229 s h eq) (add 1750 (c201 s h eq) (add 1642 (c175 s h eq) (add 1648 (c178 s h eq) (add 1654 (c181 s h eq) (add 1743 (c266 s h eq) (add 1651 (c317 s h eq) (add 825 (c328 s h eq) (add 1650 (c378 s h eq) (add 803 (c386 s h eq) (add 1744 (c444 s h eq) (add 896 (c457 s h eq) (add 801 (c481 s h eq) (add 813 (c482 s h eq) (add 894 (c483 s h eq) (add 1281 (c3 s h) (add 815 (c277 s h eq) (add 827 (c278 s h eq) (add 1569 (c279 s h eq) (add 1581 (c280 s h eq) (add 1746 (c283 s h eq) (add 1570 (c286 s h eq) (add 989 (c5 s h) (add 1557 (c6 s h) (add 1582 (c422 s h eq) (add 1558 (c241 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c485 : Cut (present s) (2^1281) (2^1746) := propagate (add 1575 (c149 s h eq) (add 1578 (c152 s h eq) (add 2349 (c224 s h eq) (add 1593 (c155 s h eq) (add 1599 (c158 s h eq) (add 1602 (c161 s h eq) (add 1605 (c164 s h eq) (add 1989 (c220 s h eq) (add 1737 (c195 s h eq) (add 2037 (c221 s h eq) (add 1749 (c200 s h eq) (add 1641 (c174 s h eq) (add 1647 (c177 s h eq) (add 1653 (c180 s h eq) (add 1576 (c150 s h eq) (add 1579 (c153 s h eq) (add 2350 (c225 s h eq) (add 1594 (c156 s h eq) (add 1600 (c159 s h eq) (add 1603 (c162 s h eq) (add 1606 (c165 s h eq) (add 2374 (c227 s h eq) (add 1738 (c196 s h eq) (add 2518 (c231 s h eq) (add 1747 (c198 s h eq) (add 2422 (c229 s h eq) (add 1750 (c201 s h eq) (add 1642 (c175 s h eq) (add 1648 (c178 s h eq) (add 1654 (c181 s h eq) (add 1306 (c147 s h eq) (add 541 (c34 s h eq) (add 544 (c37 s h eq) (add 676 (c61 s h eq) (add 553 (c42 s h eq) (add 1324 (c148 s h eq) (add 556 (c45 s h eq) (add 442 (c12 s h eq) (add 724 (c72 s h eq) (add 460 (c16 s h eq) (add 721 (c69 s h eq) (add 628 (c52 s h eq) (add 490 (c23 s h eq) (add 496 (c26 s h eq) (add 1569 (c279 s h eq) (add 1581 (c280 s h eq) (add 1650 (c281 s h eq) (add 1743 (c282 s h eq) (add 1570 (c286 s h eq) (add 1744 (c350 s h eq) (add 508 (c402 s h eq) (add 535 (c433 s h eq) (add 538 (c463 s h eq) (add 1557 (c6 s h) (add 1558 (c241 s h eq) (add 1651 (c302 s h eq) (add 1582 (c7 s h) (add 448 (c233 s h eq) (add 532 (c408 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c486 : Cut (present s) (2^1582) 0 := propagate (add 1306 (c147 s h eq) (add 541 (c34 s h eq) (add 544 (c37 s h eq) (add 676 (c61 s h eq) (add 553 (c42 s h eq) (add 1324 (c148 s h eq) (add 556 (c45 s h eq) (add 442 (c12 s h eq) (add 724 (c72 s h eq) (add 460 (c16 s h eq) (add 721 (c69 s h eq) (add 628 (c52 s h eq) (add 490 (c23 s h eq) (add 496 (c26 s h eq) (add 448 (c233 s h eq) (add 508 (c403 s h eq) (add 532 (c408 s h eq) (add 535 (c435 s h eq) (add 538 (c465 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c487 : Cut (present s) (2^1569) (2^1281 ||| 2^825 ||| 2^801) := propagate (add 789 (c76 s h eq) (add 897 (c107 s h eq) (add 807 (c79 s h eq) (add 810 (c82 s h eq) (add 2349 (c224 s h eq) (add 1233 (c146 s h eq) (add 969 (c119 s h eq) (add 843 (c85 s h eq) (add 846 (c88 s h eq) (add 993 (c128 s h eq) (add 849 (c91 s h eq) (add 987 (c124 s h eq) (add 990 (c125 s h eq) (add 891 (c104 s h eq) (add 873 (c98 s h eq) (add 813 (c250 s h eq) (add 894 (c257 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c488 : Cut (present s) (2^1558 ||| 2^1581) (2^1281 ||| 2^801) := propagate (add 789 (c76 s h eq) (add 897 (c107 s h eq) (add 807 (c79 s h eq) (add 810 (c82 s h eq) (add 2349 (c224 s h eq) (add 1233 (c146 s h eq) (add 969 (c119 s h eq) (add 843 (c85 s h eq) (add 846 (c88 s h eq) (add 993 (c128 s h eq) (add 849 (c91 s h eq) (add 987 (c124 s h eq) (add 990 (c125 s h eq) (add 891 (c104 s h eq) (add 873 (c98 s h eq) (add 899 (c108 s h eq) (add 791 (c78 s h eq) (add 809 (c81 s h eq) (add 812 (c84 s h eq) (add 2351 (c226 s h eq) (add 2531 (c232 s h eq) (add 971 (c121 s h eq) (add 845 (c87 s h eq) (add 848 (c90 s h eq) (add 2387 (c228 s h eq) (add 851 (c93 s h eq) (add 2435 (c230 s h eq) (add 995 (c130 s h eq) (add 992 (c127 s h eq) (add 893 (c106 s h eq) (add 875 (c100 s h eq) (add 827 (c240 s h eq) (add 825 (c239 s h eq) (add 813 (c251 s h eq) (add 803 (c259 s h eq) (add 815 (c311 s h eq) (add 989 (c424 s h eq) (add 894 (c3 s h) (add 896 (c5 s h) (add 0 (c255 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c489 : Cut (present s) (2^448 ||| 2^1558 ||| 2^1743) (2^1063 ||| 2^988 ||| 2^895 ||| 2^802) := propagate (add 901 (c109 s h eq) (add 904 (c110 s h eq) (add 1033 (c136 s h eq) (add 907 (c111 s h eq) (add 1036 (c137 s h eq) (add 910 (c112 s h eq) (add 1039 (c138 s h eq) (add 1042 (c139 s h eq) (add 916 (c113 s h eq) (add 790 (c77 s h eq) (add 1306 (c147 s h eq) (add 922 (c114 s h eq) (add 1060 (c140 s h eq) (add 1324 (c148 s h eq) (add 808 (c80 s h eq) (add 937 (c115 s h eq) (add 1066 (c141 s h eq) (add 811 (c83 s h eq) (add 940 (c116 s h eq) (add 2350 (c225 s h eq) (add 943 (c117 s h eq) (add 946 (c118 s h eq) (add 1081 (c142 s h eq) (add 1084 (c143 s h eq) (add 1087 (c144 s h eq) (add 1090 (c145 s h eq) (add 2374 (c227 s h eq) (add 970 (c120 s h eq) (add 844 (c86 s h eq) (add 847 (c89 s h eq) (add 850 (c92 s h eq) (add 979 (c122 s h eq) (add 2518 (c231 s h eq) (add 853 (c94 s h eq) (add 982 (c123 s h eq) (add 856 (c95 s h eq) (add 859 (c96 s h eq) (add 2422 (c229 s h eq) (add 862 (c97 s h eq) (add 991 (c126 s h eq) (add 994 (c129 s h eq) (add 997 (c131 s h eq) (add 1000 (c132 s h eq) (add 874 (c99 s h eq) (add 880 (c101 s h eq) (add 883 (c102 s h eq) (add 1012 (c133 s h eq) (add 1018 (c135 s h eq) (add 886 (c103 s h eq) (add 1015 (c134 s h eq) (add 892 (c105 s h eq) (add 976 (c275 s h eq) (add 919 (c274 s h eq) (add 898 (c273 s h eq) (add 835 (c271 s h eq) (add 814 (c269 s h eq) (add 838 (c243 s h eq) (add 826 (c238 s h eq) (add 832 (c270 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c490 : Cut (present s) (2^449 ||| 2^532) (2^1281 ||| 2^696 ||| 2^603 ||| 2^591 ||| 2^513 ||| 2^507) := propagate (add 516 (c31 s h eq) (add 519 (c32 s h eq) (add 648 (c58 s h eq) (add 651 (c59 s h eq) (add 405 (c9 s h eq) (add 540 (c33 s h eq) (add 543 (c36 s h eq) (add 417 (c10 s h eq) (add 546 (c39 s h eq) (add 675 (c60 s h eq) (add 549 (c40 s h eq) (add 678 (c63 s h eq) (add 423 (c11 s h eq) (add 552 (c41 s h eq) (add 681 (c64 s h eq) (add 555 (c44 s h eq) (add 684 (c65 s h eq) (add 558 (c46 s h eq) (add 687 (c66 s h eq) (add 561 (c47 s h eq) (add 564 (c48 s h eq) (add 567 (c49 s h eq) (add 699 (c67 s h eq) (add 450 (c14 s h eq) (add 1989 (c220 s h eq) (add 585 (c50 s h eq) (add 459 (c15 s h eq) (add 1233 (c146 s h eq) (add 462 (c18 s h eq) (add 720 (c68 s h eq) (add 465 (c19 s h eq) (add 723 (c71 s h eq) (add 468 (c20 s h eq) (add 726 (c74 s h eq) (add 471 (c21 s h eq) (add 729 (c75 s h eq) (add 2037 (c221 s h eq) (add 489 (c22 s h eq) (add 495 (c25 s h eq) (add 498 (c28 s h eq) (add 627 (c51 s h eq) (add 639 (c57 s h eq) (add 501 (c29 s h eq) (add 630 (c54 s h eq) (add 633 (c55 s h eq) (add 636 (c56 s h eq) (add 510 (c30 s h eq) (add 537 (c416 s h eq) (add 531 (c414 s h eq) (add 441 (c411 s h eq) (add 447 (c412 s h eq) (add 453 (c413 s h eq) (add 534 (c415 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c491 : Cut (present s) (2^532) (2^1281 ||| 2^696 ||| 2^603 ||| 2^591 ||| 2^557 ||| 2^513 ||| 2^509 ||| 2^507) := propagate (add 2075 (c222 s h eq) (add 542 (c35 s h eq) (add 2081 (c223 s h eq) (add 545 (c38 s h eq) (add 677 (c62 s h eq) (add 554 (c43 s h eq) (add 443 (c13 s h eq) (add 725 (c73 s h eq) (add 461 (c17 s h eq) (add 722 (c70 s h eq) (add 629 (c53 s h eq) (add 491 (c24 s h eq) (add 497 (c27 s h eq) (add 516 (c31 s h eq) (add 519 (c32 s h eq) (add 648 (c58 s h eq) (add 651 (c59 s h eq) (add 405 (c9 s h eq) (add 540 (c33 s h eq) (add 543 (c36 s h eq) (add 417 (c10 s h eq) (add 546 (c39 s h eq) (add 675 (c60 s h eq) (add 549 (c40 s h eq) (add 678 (c63 s h eq) (add 423 (c11 s h eq) (add 552 (c41 s h eq) (add 681 (c64 s h eq) (add 555 (c44 s h eq) (add 684 (c65 s h eq) (add 558 (c46 s h eq) (add 687 (c66 s h eq) (add 561 (c47 s h eq) (add 564 (c48 s h eq) (add 567 (c49 s h eq) (add 699 (c67 s h eq) (add 450 (c14 s h eq) (add 1989 (c220 s h eq) (add 585 (c50 s h eq) (add 459 (c15 s h eq) (add 1233 (c146 s h eq) (add 462 (c18 s h eq) (add 720 (c68 s h eq) (add 465 (c19 s h eq) (add 723 (c71 s h eq) (add 468 (c20 s h eq) (add 726 (c74 s h eq) (add 471 (c21 s h eq) (add 729 (c75 s h eq) (add 2037 (c221 s h eq) (add 489 (c22 s h eq) (add 495 (c25 s h eq) (add 498 (c28 s h eq) (add 627 (c51 s h eq) (add 639 (c57 s h eq) (add 501 (c29 s h eq) (add 630 (c54 s h eq) (add 633 (c55 s h eq) (add 636 (c56 s h eq) (add 510 (c30 s h eq) (add 533 (c409 s h eq) (add 539 (c410 s h eq) (add 441 (c411 s h eq) (add 531 (c414 s h eq) (add 537 (c416 s h eq) (add 449 (c490 s h eq) (add 536 (c2 s h) (add 453 (c338 s h eq) (add 534 (c340 s h eq) (add 447 (c428 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c492 : Cut (present s) (2^449 ||| 2^535) (2^1281 ||| 2^696 ||| 2^603 ||| 2^591 ||| 2^513 ||| 2^507) := propagate (add 516 (c31 s h eq) (add 519 (c32 s h eq) (add 648 (c58 s h eq) (add 651 (c59 s h eq) (add 405 (c9 s h eq) (add 540 (c33 s h eq) (add 543 (c36 s h eq) (add 417 (c10 s h eq) (add 546 (c39 s h eq) (add 675 (c60 s h eq) (add 549 (c40 s h eq) (add 678 (c63 s h eq) (add 423 (c11 s h eq) (add 552 (c41 s h eq) (add 681 (c64 s h eq) (add 555 (c44 s h eq) (add 684 (c65 s h eq) (add 558 (c46 s h eq) (add 687 (c66 s h eq) (add 561 (c47 s h eq) (add 564 (c48 s h eq) (add 567 (c49 s h eq) (add 699 (c67 s h eq) (add 450 (c14 s h eq) (add 1989 (c220 s h eq) (add 585 (c50 s h eq) (add 459 (c15 s h eq) (add 1233 (c146 s h eq) (add 462 (c18 s h eq) (add 720 (c68 s h eq) (add 465 (c19 s h eq) (add 723 (c71 s h eq) (add 468 (c20 s h eq) (add 726 (c74 s h eq) (add 471 (c21 s h eq) (add 729 (c75 s h eq) (add 2037 (c221 s h eq) (add 489 (c22 s h eq) (add 495 (c25 s h eq) (add 498 (c28 s h eq) (add 627 (c51 s h eq) (add 639 (c57 s h eq) (add 501 (c29 s h eq) (add 630 (c54 s h eq) (add 633 (c55 s h eq) (add 636 (c56 s h eq) (add 510 (c30 s h eq) (add 537 (c441 s h eq) (add 534 (c440 s h eq) (add 453 (c439 s h eq) (add 441 (c438 s h eq) (add 447 (c412 s h eq) (add 531 (c445 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c493 : Cut (present s) (2^535) (2^1281 ||| 2^696 ||| 2^603 ||| 2^591 ||| 2^557 ||| 2^513 ||| 2^509 ||| 2^507) := propagate (add 2075 (c222 s h eq) (add 542 (c35 s h eq) (add 2081 (c223 s h eq) (add 545 (c38 s h eq) (add 677 (c62 s h eq) (add 554 (c43 s h eq) (add 443 (c13 s h eq) (add 725 (c73 s h eq) (add 461 (c17 s h eq) (add 722 (c70 s h eq) (add 629 (c53 s h eq) (add 491 (c24 s h eq) (add 497 (c27 s h eq) (add 516 (c31 s h eq) (add 519 (c32 s h eq) (add 648 (c58 s h eq) (add 651 (c59 s h eq) (add 405 (c9 s h eq) (add 540 (c33 s h eq) (add 543 (c36 s h eq) (add 417 (c10 s h eq) (add 546 (c39 s h eq) (add 675 (c60 s h eq) (add 549 (c40 s h eq) (add 678 (c63 s h eq) (add 423 (c11 s h eq) (add 552 (c41 s h eq) (add 681 (c64 s h eq) (add 555 (c44 s h eq) (add 684 (c65 s h eq) (add 558 (c46 s h eq) (add 687 (c66 s h eq) (add 561 (c47 s h eq) (add 564 (c48 s h eq) (add 567 (c49 s h eq) (add 699 (c67 s h eq) (add 450 (c14 s h eq) (add 1989 (c220 s h eq) (add 585 (c50 s h eq) (add 459 (c15 s h eq) (add 1233 (c146 s h eq) (add 462 (c18 s h eq) (add 720 (c68 s h eq) (add 465 (c19 s h eq) (add 723 (c71 s h eq) (add 468 (c20 s h eq) (add 726 (c74 s h eq) (add 471 (c21 s h eq) (add 729 (c75 s h eq) (add 2037 (c221 s h eq) (add 489 (c22 s h eq) (add 495 (c25 s h eq) (add 498 (c28 s h eq) (add 627 (c51 s h eq) (add 639 (c57 s h eq) (add 501 (c29 s h eq) (add 630 (c54 s h eq) (add 633 (c55 s h eq) (add 636 (c56 s h eq) (add 510 (c30 s h eq) (add 536 (c436 s h eq) (add 539 (c437 s h eq) (add 441 (c438 s h eq) (add 453 (c439 s h eq) (add 534 (c440 s h eq) (add 537 (c441 s h eq) (add 449 (c492 s h eq) (add 533 (c2 s h) (add 531 (c359 s h eq) (add 447 (c446 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c494 : Cut (present s) (2^1558) (2^1746 ||| 2^801) := propagate (add 1575 (c149 s h eq) (add 1578 (c152 s h eq) (add 1593 (c155 s h eq) (add 1599 (c158 s h eq) (add 1602 (c161 s h eq) (add 1605 (c164 s h eq) (add 1989 (c220 s h eq) (add 1737 (c195 s h eq) (add 2037 (c221 s h eq) (add 1749 (c200 s h eq) (add 1641 (c174 s h eq) (add 1647 (c177 s h eq) (add 1653 (c180 s h eq) (add 789 (c76 s h eq) (add 897 (c107 s h eq) (add 807 (c79 s h eq) (add 810 (c82 s h eq) (add 2349 (c224 s h eq) (add 1233 (c146 s h eq) (add 969 (c119 s h eq) (add 843 (c85 s h eq) (add 846 (c88 s h eq) (add 993 (c128 s h eq) (add 849 (c91 s h eq) (add 987 (c124 s h eq) (add 990 (c125 s h eq) (add 891 (c104 s h eq) (add 873 (c98 s h eq) (add 899 (c108 s h eq) (add 791 (c78 s h eq) (add 809 (c81 s h eq) (add 812 (c84 s h eq) (add 2351 (c226 s h eq) (add 2531 (c232 s h eq) (add 971 (c121 s h eq) (add 845 (c87 s h eq) (add 848 (c90 s h eq) (add 2387 (c228 s h eq) (add 851 (c93 s h eq) (add 2435 (c230 s h eq) (add 995 (c130 s h eq) (add 992 (c127 s h eq) (add 893 (c106 s h eq) (add 875 (c100 s h eq) (add 541 (c34 s h eq) (add 544 (c37 s h eq) (add 676 (c61 s h eq) (add 553 (c42 s h eq) (add 556 (c45 s h eq) (add 442 (c12 s h eq) (add 724 (c72 s h eq) (add 460 (c16 s h eq) (add 721 (c69 s h eq) (add 628 (c52 s h eq) (add 490 (c23 s h eq) (add 496 (c26 s h eq) (add 901 (c109 s h eq) (add 904 (c110 s h eq) (add 1033 (c136 s h eq) (add 907 (c111 s h eq) (add 1036 (c137 s h eq) (add 910 (c112 s h eq) (add 1039 (c138 s h eq) (add 1042 (c139 s h eq) (add 916 (c113 s h eq) (add 790 (c77 s h eq) (add 1306 (c147 s h eq) (add 922 (c114 s h eq) (add 1060 (c140 s h eq) (add 1324 (c148 s h eq) (add 808 (c80 s h eq) (add 937 (c115 s h eq) (add 1066 (c141 s h eq) (add 811 (c83 s h eq) (add 940 (c116 s h eq) (add 2350 (c225 s h eq) (add 943 (c117 s h eq) (add 946 (c118 s h eq) (add 1081 (c142 s h eq) (add 1084 (c143 s h eq) (add 1087 (c144 s h eq) (add 1090 (c145 s h eq) (add 2374 (c227 s h eq) (add 970 (c120 s h eq) (add 844 (c86 s h eq) (add 847 (c89 s h eq) (add 850 (c92 s h eq) (add 979 (c122 s h eq) (add 2518 (c231 s h eq) (add 853 (c94 s h eq) (add 982 (c123 s h eq) (add 856 (c95 s h eq) (add 859 (c96 s h eq) (add 2422 (c229 s h eq) (add 862 (c97 s h eq) (add 991 (c126 s h eq) (add 994 (c129 s h eq) (add 997 (c131 s h eq) (add 1000 (c132 s h eq) (add 874 (c99 s h eq) (add 880 (c101 s h eq) (add 883 (c102 s h eq) (add 1012 (c133 s h eq) (add 1018 (c135 s h eq) (add 886 (c103 s h eq) (add 1015 (c134 s h eq) (add 892 (c105 s h eq) (add 1281 (c485 s h eq) (add 825 (c239 s h eq) (add 827 (c240 s h eq) (add 1557 (c241 s h eq) (add 1650 (c242 s h eq) (add 838 (c243 s h eq) (add 557 (c258 s h eq) (add 603 (c430 s h eq) (add 696 (c432 s h eq) (add 1569 (c487 s h eq) (add 1581 (c488 s h eq) (add 1743 (c6 s h) (add 813 (c252 s h eq) (add 509 (c263 s h eq) (add 507 (c267 s h eq) (add 513 (c268 s h eq) (add 814 (c269 s h eq) (add 835 (c271 s h eq) (add 898 (c273 s h eq) (add 919 (c274 s h eq) (add 976 (c275 s h eq) (add 815 (c323 s h eq) (add 591 (c342 s h eq) (add 508 (c405 s h eq) (add 894 (c3 s h) (add 896 (c255 s h eq) (add 989 (c256 s h eq) (add 895 (c272 s h eq) (add 1063 (c276 s h eq) (add 988 (c401 s h eq) (add 803 (c5 s h) (add 802 (c262 s h eq) (add 448 (c489 s h eq) (add 532 (c491 s h eq) (add 535 (c493 s h eq) (add 538 (c1 s h) (add 826 (c475 s h eq) (add 832 (c476 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c495 : Cut (present s) (2^1570) (2^1746 ||| 2^801) := propagate (add 789 (c76 s h eq) (add 897 (c107 s h eq) (add 807 (c79 s h eq) (add 810 (c82 s h eq) (add 1233 (c146 s h eq) (add 969 (c119 s h eq) (add 843 (c85 s h eq) (add 846 (c88 s h eq) (add 993 (c128 s h eq) (add 849 (c91 s h eq) (add 987 (c124 s h eq) (add 990 (c125 s h eq) (add 891 (c104 s h eq) (add 873 (c98 s h eq) (add 899 (c108 s h eq) (add 791 (c78 s h eq) (add 809 (c81 s h eq) (add 812 (c84 s h eq) (add 971 (c121 s h eq) (add 845 (c87 s h eq) (add 848 (c90 s h eq) (add 851 (c93 s h eq) (add 995 (c130 s h eq) (add 992 (c127 s h eq) (add 893 (c106 s h eq) (add 875 (c100 s h eq) (add 1575 (c149 s h eq) (add 1578 (c152 s h eq) (add 2349 (c224 s h eq) (add 1593 (c155 s h eq) (add 1599 (c158 s h eq) (add 1602 (c161 s h eq) (add 1605 (c164 s h eq) (add 1989 (c220 s h eq) (add 1737 (c195 s h eq) (add 2037 (c221 s h eq) (add 1749 (c200 s h eq) (add 1641 (c174 s h eq) (add 1647 (c177 s h eq) (add 1653 (c180 s h eq) (add 1793 (c212 s h eq) (add 1796 (c213 s h eq) (add 1670 (c184 s h eq) (add 1799 (c214 s h eq) (add 1673 (c185 s h eq) (add 1676 (c186 s h eq) (add 1679 (c187 s h eq) (add 1685 (c188 s h eq) (add 1688 (c189 s h eq) (add 2075 (c222 s h eq) (add 1691 (c190 s h eq) (add 1694 (c191 s h eq) (add 2081 (c223 s h eq) (add 1697 (c192 s h eq) (add 1700 (c193 s h eq) (add 1829 (c215 s h eq) (add 1703 (c194 s h eq) (add 1577 (c151 s h eq) (add 1835 (c216 s h eq) (add 1580 (c154 s h eq) (add 2351 (c226 s h eq) (add 1838 (c217 s h eq) (add 1841 (c218 s h eq) (add 1844 (c484 s h eq) (add 1847 (c219 s h eq) (add 1595 (c157 s h eq) (add 1601 (c160 s h eq) (add 1604 (c163 s h eq) (add 1607 (c166 s h eq) (add 1739 (c197 s h eq) (add 1613 (c167 s h eq) (add 1616 (c168 s h eq) (add 2531 (c232 s h eq) (add 2387 (c228 s h eq) (add 1619 (c169 s h eq) (add 1748 (c199 s h eq) (add 1622 (c170 s h eq) (add 1751 (c202 s h eq) (add 1625 (c171 s h eq) (add 1628 (c172 s h eq) (add 1757 (c203 s h eq) (add 2435 (c230 s h eq) (add 1631 (c173 s h eq) (add 1760 (c204 s h eq) (add 1790 (c211 s h eq) (add 1763 (c205 s h eq) (add 1766 (c206 s h eq) (add 1769 (c207 s h eq) (add 1643 (c176 s h eq) (add 1649 (c179 s h eq) (add 1787 (c210 s h eq) (add 1781 (c208 s h eq) (add 1655 (c182 s h eq) (add 1784 (c209 s h eq) (add 1661 (c183 s h eq) (add 1281 (c485 s h eq) (add 813 (c284 s h eq) (add 825 (c285 s h eq) (add 815 (c287 s h eq) (add 827 (c288 s h eq) (add 1569 (c289 s h eq) (add 1581 (c290 s h eq) (add 1650 (c291 s h eq) (add 1571 (c292 s h eq) (add 1583 (c293 s h eq) (add 1652 (c294 s h eq) (add 1664 (c295 s h eq) (add 1667 (c296 s h eq) (add 989 (c297 s h eq) (add 894 (c3 s h) (add 1832 (c478 s h eq) (add 896 (c255 s h eq) (add 803 (c5 s h) (add 1557 (c299 s h eq) (add 1559 (c300 s h eq) (add 1743 (c6 s h) (add 1745 (c8 s h) (add 0 (c264 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c496 : Cut (present s) (2^538 ||| 2^1743) (2^1281 ||| 2^696 ||| 2^557 ||| 2^539 ||| 2^533) := propagate (add 2075 (c222 s h eq) (add 542 (c35 s h eq) (add 2081 (c223 s h eq) (add 545 (c38 s h eq) (add 677 (c62 s h eq) (add 554 (c43 s h eq) (add 443 (c13 s h eq) (add 725 (c73 s h eq) (add 461 (c17 s h eq) (add 722 (c70 s h eq) (add 629 (c53 s h eq) (add 491 (c24 s h eq) (add 497 (c27 s h eq) (add 516 (c31 s h eq) (add 519 (c32 s h eq) (add 648 (c58 s h eq) (add 651 (c59 s h eq) (add 405 (c9 s h eq) (add 540 (c33 s h eq) (add 543 (c36 s h eq) (add 417 (c10 s h eq) (add 546 (c39 s h eq) (add 675 (c60 s h eq) (add 549 (c40 s h eq) (add 678 (c63 s h eq) (add 423 (c11 s h eq) (add 552 (c41 s h eq) (add 681 (c64 s h eq) (add 555 (c44 s h eq) (add 684 (c65 s h eq) (add 558 (c46 s h eq) (add 687 (c66 s h eq) (add 561 (c47 s h eq) (add 564 (c48 s h eq) (add 567 (c49 s h eq) (add 699 (c67 s h eq) (add 450 (c14 s h eq) (add 1989 (c220 s h eq) (add 585 (c50 s h eq) (add 459 (c15 s h eq) (add 1233 (c146 s h eq) (add 462 (c18 s h eq) (add 720 (c68 s h eq) (add 465 (c19 s h eq) (add 723 (c71 s h eq) (add 468 (c20 s h eq) (add 726 (c74 s h eq) (add 471 (c21 s h eq) (add 729 (c75 s h eq) (add 2037 (c221 s h eq) (add 489 (c22 s h eq) (add 495 (c25 s h eq) (add 498 (c28 s h eq) (add 627 (c51 s h eq) (add 639 (c57 s h eq) (add 501 (c29 s h eq) (add 630 (c54 s h eq) (add 633 (c55 s h eq) (add 636 (c56 s h eq) (add 510 (c30 s h eq) (add 603 (c462 s h eq) (add 591 (c342 s h eq) (add 513 (c268 s h eq) (add 507 (c267 s h eq) (add 509 (c263 s h eq) (add 536 (c467 s h eq) (add 441 (c470 s h eq) (add 453 (c471 s h eq) (add 531 (c472 s h eq) (add 534 (c473 s h eq) (add 537 (c474 s h eq) (add 449 (c2 s h) (add 447 (c0 s h) (add 0 (c412 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c497 : Cut (present s) (2^894 ||| 2^1651 ||| 2^1743) (2^1281) := propagate (add 1793 (c212 s h eq) (add 1796 (c213 s h eq) (add 1670 (c184 s h eq) (add 1799 (c214 s h eq) (add 1673 (c185 s h eq) (add 1676 (c186 s h eq) (add 1679 (c187 s h eq) (add 1685 (c188 s h eq) (add 1688 (c189 s h eq) (add 1691 (c190 s h eq) (add 1694 (c191 s h eq) (add 1697 (c192 s h eq) (add 1700 (c193 s h eq) (add 1829 (c215 s h eq) (add 1703 (c194 s h eq) (add 1577 (c151 s h eq) (add 1835 (c216 s h eq) (add 1580 (c154 s h eq) (add 2351 (c226 s h eq) (add 1838 (c217 s h eq) (add 1841 (c218 s h eq) (add 1844 (c484 s h eq) (add 1847 (c219 s h eq) (add 1595 (c157 s h eq) (add 1601 (c160 s h eq) (add 1604 (c163 s h eq) (add 1607 (c166 s h eq) (add 1739 (c197 s h eq) (add 1613 (c167 s h eq) (add 1616 (c168 s h eq) (add 2531 (c232 s h eq) (add 2387 (c228 s h eq) (add 1619 (c169 s h eq) (add 1748 (c199 s h eq) (add 1622 (c170 s h eq) (add 1751 (c202 s h eq) (add 1625 (c171 s h eq) (add 1628 (c172 s h eq) (add 1757 (c203 s h eq) (add 2435 (c230 s h eq) (add 1631 (c173 s h eq) (add 1760 (c204 s h eq) (add 1790 (c211 s h eq) (add 1763 (c205 s h eq) (add 1766 (c206 s h eq) (add 1769 (c207 s h eq) (add 1643 (c176 s h eq) (add 1649 (c179 s h eq) (add 1787 (c210 s h eq) (add 1781 (c208 s h eq) (add 1655 (c182 s h eq) (add 1784 (c209 s h eq) (add 1661 (c183 s h eq) (add 1306 (c147 s h eq) (add 541 (c34 s h eq) (add 544 (c37 s h eq) (add 676 (c61 s h eq) (add 553 (c42 s h eq) (add 1324 (c148 s h eq) (add 556 (c45 s h eq) (add 442 (c12 s h eq) (add 724 (c72 s h eq) (add 460 (c16 s h eq) (add 721 (c69 s h eq) (add 628 (c52 s h eq) (add 490 (c23 s h eq) (add 496 (c26 s h eq) (add 2075 (c222 s h eq) (add 542 (c35 s h eq) (add 2081 (c223 s h eq) (add 545 (c38 s h eq) (add 677 (c62 s h eq) (add 554 (c43 s h eq) (add 443 (c13 s h eq) (add 725 (c73 s h eq) (add 461 (c17 s h eq) (add 722 (c70 s h eq) (add 629 (c53 s h eq) (add 491 (c24 s h eq) (add 497 (c27 s h eq) (add 516 (c31 s h eq) (add 519 (c32 s h eq) (add 648 (c58 s h eq) (add 651 (c59 s h eq) (add 405 (c9 s h eq) (add 540 (c33 s h eq) (add 543 (c36 s h eq) (add 417 (c10 s h eq) (add 546 (c39 s h eq) (add 675 (c60 s h eq) (add 549 (c40 s h eq) (add 678 (c63 s h eq) (add 423 (c11 s h eq) (add 552 (c41 s h eq) (add 681 (c64 s h eq) (add 555 (c44 s h eq) (add 684 (c65 s h eq) (add 558 (c46 s h eq) (add 687 (c66 s h eq) (add 561 (c47 s h eq) (add 564 (c48 s h eq) (add 567 (c49 s h eq) (add 699 (c67 s h eq) (add 450 (c14 s h eq) (add 1989 (c220 s h eq) (add 585 (c50 s h eq) (add 459 (c15 s h eq) (add 1233 (c146 s h eq) (add 462 (c18 s h eq) (add 720 (c68 s h eq) (add 465 (c19 s h eq) (add 723 (c71 s h eq) (add 468 (c20 s h eq) (add 726 (c74 s h eq) (add 471 (c21 s h eq) (add 729 (c75 s h eq) (add 2037 (c221 s h eq) (add 489 (c22 s h eq) (add 495 (c25 s h eq) (add 498 (c28 s h eq) (add 627 (c51 s h eq) (add 639 (c57 s h eq) (add 501 (c29 s h eq) (add 630 (c54 s h eq) (add 633 (c55 s h eq) (add 636 (c56 s h eq) (add 510 (c30 s h eq) (add 1583 (c324 s h eq) (add 603 (c462 s h eq) (add 508 (c405 s h eq) (add 591 (c342 s h eq) (add 513 (c268 s h eq) (add 507 (c267 s h eq) (add 1832 (c265 s h eq) (add 1745 (c264 s h eq) (add 509 (c263 s h eq) (add 1652 (c307 s h eq) (add 1571 (c306 s h eq) (add 1559 (c305 s h eq) (add 557 (c301 s h eq) (add 696 (c343 s h eq) (add 1664 (c335 s h eq) (add 532 (c491 s h eq) (add 535 (c493 s h eq) (add 1667 (c8 s h) (add 533 (c336 s h eq) (add 539 (c337 s h eq) (add 538 (c496 s h eq) (add 448 (c1 s h) (add 449 (c234 s h eq) (add 441 (c235 s h eq) (add 447 (c236 s h eq) (add 453 (c237 s h eq) (add 536 (c2 s h) (add 534 (c340 s h eq) (add 537 (c341 s h eq) (add 531 (c339 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c498 : Cut (present s) (2^1651 ||| 2^1743) (2^1281 ||| 2^801) := propagate (add 789 (c76 s h eq) (add 897 (c107 s h eq) (add 807 (c79 s h eq) (add 810 (c82 s h eq) (add 2349 (c224 s h eq) (add 1233 (c146 s h eq) (add 969 (c119 s h eq) (add 843 (c85 s h eq) (add 846 (c88 s h eq) (add 993 (c128 s h eq) (add 849 (c91 s h eq) (add 987 (c124 s h eq) (add 990 (c125 s h eq) (add 891 (c104 s h eq) (add 873 (c98 s h eq) (add 1793 (c212 s h eq) (add 1796 (c213 s h eq) (add 1670 (c184 s h eq) (add 1799 (c214 s h eq) (add 1673 (c185 s h eq) (add 1676 (c186 s h eq) (add 1679 (c187 s h eq) (add 1685 (c188 s h eq) (add 1688 (c189 s h eq) (add 2075 (c222 s h eq) (add 1691 (c190 s h eq) (add 1694 (c191 s h eq) (add 2081 (c223 s h eq) (add 1697 (c192 s h eq) (add 1700 (c193 s h eq) (add 1829 (c215 s h eq) (add 1703 (c194 s h eq) (add 1577 (c151 s h eq) (add 1835 (c216 s h eq) (add 1580 (c154 s h eq) (add 2351 (c226 s h eq) (add 1838 (c217 s h eq) (add 1841 (c218 s h eq) (add 1844 (c484 s h eq) (add 1847 (c219 s h eq) (add 1595 (c157 s h eq) (add 1601 (c160 s h eq) (add 1604 (c163 s h eq) (add 1607 (c166 s h eq) (add 1739 (c197 s h eq) (add 1613 (c167 s h eq) (add 1616 (c168 s h eq) (add 2531 (c232 s h eq) (add 2387 (c228 s h eq) (add 1619 (c169 s h eq) (add 1748 (c199 s h eq) (add 1622 (c170 s h eq) (add 1751 (c202 s h eq) (add 1625 (c171 s h eq) (add 1628 (c172 s h eq) (add 1757 (c203 s h eq) (add 2435 (c230 s h eq) (add 1631 (c173 s h eq) (add 1760 (c204 s h eq) (add 1790 (c211 s h eq) (add 1763 (c205 s h eq) (add 1766 (c206 s h eq) (add 1769 (c207 s h eq) (add 1643 (c176 s h eq) (add 1649 (c179 s h eq) (add 1787 (c210 s h eq) (add 1781 (c208 s h eq) (add 1655 (c182 s h eq) (add 1784 (c209 s h eq) (add 1661 (c183 s h eq) (add 901 (c109 s h eq) (add 904 (c110 s h eq) (add 1033 (c136 s h eq) (add 907 (c111 s h eq) (add 1036 (c137 s h eq) (add 910 (c112 s h eq) (add 1039 (c138 s h eq) (add 1042 (c139 s h eq) (add 916 (c113 s h eq) (add 790 (c77 s h eq) (add 1306 (c147 s h eq) (add 922 (c114 s h eq) (add 1060 (c140 s h eq) (add 1324 (c148 s h eq) (add 808 (c80 s h eq) (add 937 (c115 s h eq) (add 1066 (c141 s h eq) (add 811 (c83 s h eq) (add 940 (c116 s h eq) (add 2350 (c225 s h eq) (add 943 (c117 s h eq) (add 946 (c118 s h eq) (add 1081 (c142 s h eq) (add 1084 (c143 s h eq) (add 1087 (c144 s h eq) (add 1090 (c145 s h eq) (add 2374 (c227 s h eq) (add 970 (c120 s h eq) (add 844 (c86 s h eq) (add 847 (c89 s h eq) (add 850 (c92 s h eq) (add 979 (c122 s h eq) (add 2518 (c231 s h eq) (add 853 (c94 s h eq) (add 982 (c123 s h eq) (add 856 (c95 s h eq) (add 859 (c96 s h eq) (add 2422 (c229 s h eq) (add 862 (c97 s h eq) (add 991 (c126 s h eq) (add 994 (c129 s h eq) (add 997 (c131 s h eq) (add 1000 (c132 s h eq) (add 874 (c99 s h eq) (add 880 (c101 s h eq) (add 883 (c102 s h eq) (add 1012 (c133 s h eq) (add 1018 (c135 s h eq) (add 886 (c103 s h eq) (add 1015 (c134 s h eq) (add 892 (c105 s h eq) (add 976 (c460 s h eq) (add 898 (c459 s h eq) (add 895 (c332 s h eq) (add 814 (c309 s h eq) (add 802 (c308 s h eq) (add 1652 (c307 s h eq) (add 1571 (c306 s h eq) (add 1559 (c305 s h eq) (add 813 (c252 s h eq) (add 1745 (c264 s h eq) (add 1832 (c265 s h eq) (add 835 (c271 s h eq) (add 919 (c274 s h eq) (add 1583 (c324 s h eq) (add 894 (c497 s h eq) (add 825 (c3 s h) (add 1667 (c327 s h eq) (add 826 (c329 s h eq) (add 832 (c330 s h eq) (add 838 (c331 s h eq) (add 1664 (c8 s h) (add 988 (c333 s h eq) (add 1063 (c334 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c499 : Cut (present s) (2^1651) (2^1746 ||| 2^801) := propagate (add 1575 (c149 s h eq) (add 1578 (c152 s h eq) (add 2349 (c224 s h eq) (add 1593 (c155 s h eq) (add 1599 (c158 s h eq) (add 1602 (c161 s h eq) (add 1605 (c164 s h eq) (add 1989 (c220 s h eq) (add 1737 (c195 s h eq) (add 2037 (c221 s h eq) (add 1749 (c200 s h eq) (add 1641 (c174 s h eq) (add 1647 (c177 s h eq) (add 1653 (c180 s h eq) (add 1793 (c212 s h eq) (add 1796 (c213 s h eq) (add 1670 (c184 s h eq) (add 1799 (c214 s h eq) (add 1673 (c185 s h eq) (add 1676 (c186 s h eq) (add 1679 (c187 s h eq) (add 1685 (c188 s h eq) (add 1688 (c189 s h eq) (add 2075 (c222 s h eq) (add 1691 (c190 s h eq) (add 1694 (c191 s h eq) (add 2081 (c223 s h eq) (add 1697 (c192 s h eq) (add 1700 (c193 s h eq) (add 1829 (c215 s h eq) (add 1703 (c194 s h eq) (add 1577 (c151 s h eq) (add 1835 (c216 s h eq) (add 1580 (c154 s h eq) (add 2351 (c226 s h eq) (add 1838 (c217 s h eq) (add 1841 (c218 s h eq) (add 1844 (c484 s h eq) (add 1847 (c219 s h eq) (add 1595 (c157 s h eq) (add 1601 (c160 s h eq) (add 1604 (c163 s h eq) (add 1607 (c166 s h eq) (add 1739 (c197 s h eq) (add 1613 (c167 s h eq) (add 1616 (c168 s h eq) (add 2531 (c232 s h eq) (add 2387 (c228 s h eq) (add 1619 (c169 s h eq) (add 1748 (c199 s h eq) (add 1622 (c170 s h eq) (add 1751 (c202 s h eq) (add 1625 (c171 s h eq) (add 1628 (c172 s h eq) (add 1757 (c203 s h eq) (add 2435 (c230 s h eq) (add 1631 (c173 s h eq) (add 1760 (c204 s h eq) (add 1790 (c211 s h eq) (add 1763 (c205 s h eq) (add 1766 (c206 s h eq) (add 1769 (c207 s h eq) (add 1643 (c176 s h eq) (add 1649 (c179 s h eq) (add 1787 (c210 s h eq) (add 1781 (c208 s h eq) (add 1655 (c182 s h eq) (add 1784 (c209 s h eq) (add 1661 (c183 s h eq) (add 1281 (c485 s h eq) (add 1557 (c302 s h eq) (add 1569 (c303 s h eq) (add 1650 (c304 s h eq) (add 1559 (c305 s h eq) (add 1571 (c306 s h eq) (add 1652 (c307 s h eq) (add 1743 (c498 s h eq) (add 1581 (c6 s h) (add 825 (c310 s h eq) (add 1583 (c313 s h eq) (add 1664 (c314 s h eq) (add 1667 (c315 s h eq) (add 1745 (c316 s h eq) (add 1832 (c478 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c500 : Cut (present s) (2^1559) (2^1746 ||| 2^801) := propagate (add 1654 (c181 s h eq) (add 1648 (c178 s h eq) (add 1642 (c175 s h eq) (add 1750 (c201 s h eq) (add 2422 (c229 s h eq) (add 1747 (c198 s h eq) (add 2518 (c231 s h eq) (add 1738 (c196 s h eq) (add 2374 (c227 s h eq) (add 1606 (c165 s h eq) (add 1603 (c162 s h eq) (add 1600 (c159 s h eq) (add 1594 (c156 s h eq) (add 1582 (c486 s h eq) (add 2350 (c225 s h eq) (add 1579 (c153 s h eq) (add 1576 (c150 s h eq) (add 789 (c76 s h eq) (add 897 (c107 s h eq) (add 807 (c79 s h eq) (add 810 (c82 s h eq) (add 1233 (c146 s h eq) (add 969 (c119 s h eq) (add 843 (c85 s h eq) (add 846 (c88 s h eq) (add 993 (c128 s h eq) (add 849 (c91 s h eq) (add 987 (c124 s h eq) (add 990 (c125 s h eq) (add 891 (c104 s h eq) (add 873 (c98 s h eq) (add 1575 (c149 s h eq) (add 1578 (c152 s h eq) (add 2349 (c224 s h eq) (add 1593 (c155 s h eq) (add 1599 (c158 s h eq) (add 1602 (c161 s h eq) (add 1605 (c164 s h eq) (add 1989 (c220 s h eq) (add 1737 (c195 s h eq) (add 2037 (c221 s h eq) (add 1749 (c200 s h eq) (add 1641 (c174 s h eq) (add 1647 (c177 s h eq) (add 1653 (c180 s h eq) (add 899 (c108 s h eq) (add 791 (c78 s h eq) (add 809 (c81 s h eq) (add 812 (c84 s h eq) (add 2351 (c226 s h eq) (add 2531 (c232 s h eq) (add 971 (c121 s h eq) (add 845 (c87 s h eq) (add 848 (c90 s h eq) (add 2387 (c228 s h eq) (add 851 (c93 s h eq) (add 2435 (c230 s h eq) (add 995 (c130 s h eq) (add 992 (c127 s h eq) (add 893 (c106 s h eq) (add 875 (c100 s h eq) (add 1558 (c494 s h eq) (add 1570 (c495 s h eq) (add 1651 (c499 s h eq) (add 1744 (c7 s h) (add 1743 (c370 s h eq) (add 815 (c351 s h eq) (add 813 (c349 s h eq) (add 1281 (c485 s h eq) (add 825 (c325 s h eq) (add 1650 (c372 s h eq) (add 1557 (c381 s h eq) (add 827 (c395 s h eq) (add 989 (c425 s h eq) (add 1569 (c487 s h eq) (add 894 (c3 s h) (add 1581 (c6 s h) (add 896 (c255 s h eq) (add 803 (c391 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c501 : Cut (present s) (2^1571) (2^1746 ||| 2^1743 ||| 2^815) := propagate (add 1575 (c149 s h eq) (add 1578 (c152 s h eq) (add 2349 (c224 s h eq) (add 1593 (c155 s h eq) (add 1599 (c158 s h eq) (add 1602 (c161 s h eq) (add 1605 (c164 s h eq) (add 1989 (c220 s h eq) (add 1737 (c195 s h eq) (add 2037 (c221 s h eq) (add 1749 (c200 s h eq) (add 1641 (c174 s h eq) (add 1647 (c177 s h eq) (add 1653 (c180 s h eq) (add 899 (c108 s h eq) (add 791 (c78 s h eq) (add 809 (c81 s h eq) (add 812 (c84 s h eq) (add 2351 (c226 s h eq) (add 2531 (c232 s h eq) (add 971 (c121 s h eq) (add 845 (c87 s h eq) (add 848 (c90 s h eq) (add 2387 (c228 s h eq) (add 851 (c93 s h eq) (add 2435 (c230 s h eq) (add 995 (c130 s h eq) (add 992 (c127 s h eq) (add 893 (c106 s h eq) (add 875 (c100 s h eq) (add 1581 (c312 s h eq) (add 1650 (c373 s h eq) (add 827 (c396 s h eq) (add 896 (c420 s h eq) (add 989 (c426 s h eq) (add 1569 (c450 s h eq) (add 1557 (c6 s h) (add 803 (c5 s h) (add 0 (c382 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c502 : Cut (present s) (2^1583) (2^1746 ||| 2^801) := propagate (add 1654 (c181 s h eq) (add 1648 (c178 s h eq) (add 1642 (c175 s h eq) (add 1750 (c201 s h eq) (add 2422 (c229 s h eq) (add 1747 (c198 s h eq) (add 2518 (c231 s h eq) (add 1738 (c196 s h eq) (add 2374 (c227 s h eq) (add 1606 (c165 s h eq) (add 1603 (c162 s h eq) (add 1600 (c159 s h eq) (add 1594 (c156 s h eq) (add 1582 (c486 s h eq) (add 2350 (c225 s h eq) (add 1579 (c153 s h eq) (add 1576 (c150 s h eq) (add 1575 (c149 s h eq) (add 1578 (c152 s h eq) (add 1593 (c155 s h eq) (add 1599 (c158 s h eq) (add 1602 (c161 s h eq) (add 1605 (c164 s h eq) (add 1989 (c220 s h eq) (add 1737 (c195 s h eq) (add 2037 (c221 s h eq) (add 1749 (c200 s h eq) (add 1641 (c174 s h eq) (add 1647 (c177 s h eq) (add 1653 (c180 s h eq) (add 789 (c76 s h eq) (add 897 (c107 s h eq) (add 807 (c79 s h eq) (add 810 (c82 s h eq) (add 2349 (c224 s h eq) (add 1233 (c146 s h eq) (add 969 (c119 s h eq) (add 843 (c85 s h eq) (add 846 (c88 s h eq) (add 993 (c128 s h eq) (add 849 (c91 s h eq) (add 987 (c124 s h eq) (add 990 (c125 s h eq) (add 891 (c104 s h eq) (add 873 (c98 s h eq) (add 899 (c108 s h eq) (add 791 (c78 s h eq) (add 809 (c81 s h eq) (add 812 (c84 s h eq) (add 2351 (c226 s h eq) (add 2531 (c232 s h eq) (add 971 (c121 s h eq) (add 845 (c87 s h eq) (add 848 (c90 s h eq) (add 2387 (c228 s h eq) (add 851 (c93 s h eq) (add 2435 (c230 s h eq) (add 995 (c130 s h eq) (add 992 (c127 s h eq) (add 893 (c106 s h eq) (add 875 (c100 s h eq) (add 1558 (c494 s h eq) (add 1570 (c495 s h eq) (add 1651 (c499 s h eq) (add 1744 (c7 s h) (add 1743 (c370 s h eq) (add 815 (c351 s h eq) (add 813 (c349 s h eq) (add 1281 (c485 s h eq) (add 1581 (c313 s h eq) (add 1650 (c374 s h eq) (add 827 (c397 s h eq) (add 989 (c427 s h eq) (add 1569 (c451 s h eq) (add 1557 (c6 s h) (add 825 (c369 s h eq) (add 803 (c383 s h eq) (add 894 (c3 s h) (add 896 (c5 s h) (add 0 (c255 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c503 : Cut (present s) (2^1652) (2^1746 ||| 2^801) := propagate (add 1654 (c181 s h eq) (add 1648 (c178 s h eq) (add 1642 (c175 s h eq) (add 1750 (c201 s h eq) (add 1747 (c198 s h eq) (add 1738 (c196 s h eq) (add 1606 (c165 s h eq) (add 1603 (c162 s h eq) (add 1600 (c159 s h eq) (add 1594 (c156 s h eq) (add 1582 (c486 s h eq) (add 1579 (c153 s h eq) (add 1576 (c150 s h eq) (add 1575 (c149 s h eq) (add 1578 (c152 s h eq) (add 1593 (c155 s h eq) (add 1599 (c158 s h eq) (add 1602 (c161 s h eq) (add 1605 (c164 s h eq) (add 1989 (c220 s h eq) (add 1737 (c195 s h eq) (add 2037 (c221 s h eq) (add 1749 (c200 s h eq) (add 1641 (c174 s h eq) (add 1647 (c177 s h eq) (add 1653 (c180 s h eq) (add 789 (c76 s h eq) (add 897 (c107 s h eq) (add 807 (c79 s h eq) (add 810 (c82 s h eq) (add 2349 (c224 s h eq) (add 1233 (c146 s h eq) (add 969 (c119 s h eq) (add 843 (c85 s h eq) (add 846 (c88 s h eq) (add 993 (c128 s h eq) (add 849 (c91 s h eq) (add 987 (c124 s h eq) (add 990 (c125 s h eq) (add 891 (c104 s h eq) (add 873 (c98 s h eq) (add 899 (c108 s h eq) (add 791 (c78 s h eq) (add 809 (c81 s h eq) (add 812 (c84 s h eq) (add 2351 (c226 s h eq) (add 2531 (c232 s h eq) (add 971 (c121 s h eq) (add 845 (c87 s h eq) (add 848 (c90 s h eq) (add 2387 (c228 s h eq) (add 851 (c93 s h eq) (add 2435 (c230 s h eq) (add 995 (c130 s h eq) (add 992 (c127 s h eq) (add 893 (c106 s h eq) (add 875 (c100 s h eq) (add 901 (c109 s h eq) (add 904 (c110 s h eq) (add 1033 (c136 s h eq) (add 907 (c111 s h eq) (add 1036 (c137 s h eq) (add 910 (c112 s h eq) (add 1039 (c138 s h eq) (add 1042 (c139 s h eq) (add 916 (c113 s h eq) (add 790 (c77 s h eq) (add 1306 (c147 s h eq) (add 922 (c114 s h eq) (add 1060 (c140 s h eq) (add 1324 (c148 s h eq) (add 808 (c80 s h eq) (add 937 (c115 s h eq) (add 1066 (c141 s h eq) (add 811 (c83 s h eq) (add 940 (c116 s h eq) (add 2350 (c225 s h eq) (add 943 (c117 s h eq) (add 946 (c118 s h eq) (add 1081 (c142 s h eq) (add 1084 (c143 s h eq) (add 1087 (c144 s h eq) (add 1090 (c145 s h eq) (add 2374 (c227 s h eq) (add 970 (c120 s h eq) (add 844 (c86 s h eq) (add 847 (c89 s h eq) (add 850 (c92 s h eq) (add 979 (c122 s h eq) (add 2518 (c231 s h eq) (add 853 (c94 s h eq) (add 982 (c123 s h eq) (add 856 (c95 s h eq) (add 859 (c96 s h eq) (add 2422 (c229 s h eq) (add 862 (c97 s h eq) (add 991 (c126 s h eq) (add 994 (c129 s h eq) (add 997 (c131 s h eq) (add 1000 (c132 s h eq) (add 874 (c99 s h eq) (add 880 (c101 s h eq) (add 883 (c102 s h eq) (add 1012 (c133 s h eq) (add 1018 (c135 s h eq) (add 886 (c103 s h eq) (add 1015 (c134 s h eq) (add 892 (c105 s h eq) (add 1558 (c494 s h eq) (add 1570 (c495 s h eq) (add 1651 (c499 s h eq) (add 1744 (c7 s h) (add 988 (c461 s h eq) (add 919 (c448 s h eq) (add 976 (c389 s h eq) (add 1743 (c370 s h eq) (add 898 (c367 s h eq) (add 835 (c357 s h eq) (add 814 (c356 s h eq) (add 802 (c355 s h eq) (add 815 (c351 s h eq) (add 813 (c349 s h eq) (add 1281 (c485 s h eq) (add 803 (c261 s h eq) (add 1650 (c375 s h eq) (add 1557 (c384 s h eq) (add 896 (c421 s h eq) (add 1569 (c452 s h eq) (add 1581 (c6 s h) (add 825 (c310 s h eq) (add 989 (c424 s h eq) (add 894 (c3 s h) (add 827 (c5 s h) (add 895 (c272 s h eq) (add 1063 (c276 s h eq) (add 826 (c398 s h eq) (add 832 (c399 s h eq) (add 838 (c400 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c504 : Cut (present s) (2^826) (2^535 ||| 2^532 ||| 2^508) := propagate (add 1306 (c147 s h eq) (add 541 (c34 s h eq) (add 544 (c37 s h eq) (add 676 (c61 s h eq) (add 553 (c42 s h eq) (add 1324 (c148 s h eq) (add 556 (c45 s h eq) (add 442 (c12 s h eq) (add 724 (c72 s h eq) (add 460 (c16 s h eq) (add 721 (c69 s h eq) (add 628 (c52 s h eq) (add 490 (c23 s h eq) (add 496 (c26 s h eq) (add 448 (c238 s h eq) (add 538 (c475 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c505 : Cut (present s) (2^832 ||| 2^1557 ||| 2^1744) (2^535 ||| 2^532) := propagate (add 1306 (c147 s h eq) (add 541 (c34 s h eq) (add 544 (c37 s h eq) (add 676 (c61 s h eq) (add 553 (c42 s h eq) (add 1324 (c148 s h eq) (add 556 (c45 s h eq) (add 442 (c12 s h eq) (add 724 (c72 s h eq) (add 460 (c16 s h eq) (add 721 (c69 s h eq) (add 628 (c52 s h eq) (add 490 (c23 s h eq) (add 496 (c26 s h eq) (add 508 (c404 s h eq) (add 448 (c387 s h eq) (add 538 (c476 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c506 : Cut (present s) (2^1557) (2^1746 ||| 2^1063 ||| 2^801) := propagate (add 1654 (c181 s h eq) (add 1648 (c178 s h eq) (add 1642 (c175 s h eq) (add 1750 (c201 s h eq) (add 1747 (c198 s h eq) (add 1738 (c196 s h eq) (add 1606 (c165 s h eq) (add 1603 (c162 s h eq) (add 1600 (c159 s h eq) (add 1594 (c156 s h eq) (add 1582 (c486 s h eq) (add 1579 (c153 s h eq) (add 1576 (c150 s h eq) (add 789 (c76 s h eq) (add 897 (c107 s h eq) (add 807 (c79 s h eq) (add 810 (c82 s h eq) (add 2349 (c224 s h eq) (add 969 (c119 s h eq) (add 843 (c85 s h eq) (add 846 (c88 s h eq) (add 993 (c128 s h eq) (add 849 (c91 s h eq) (add 987 (c124 s h eq) (add 990 (c125 s h eq) (add 891 (c104 s h eq) (add 873 (c98 s h eq) (add 901 (c109 s h eq) (add 904 (c110 s h eq) (add 1033 (c136 s h eq) (add 907 (c111 s h eq) (add 1036 (c137 s h eq) (add 910 (c112 s h eq) (add 1039 (c138 s h eq) (add 1042 (c139 s h eq) (add 916 (c113 s h eq) (add 790 (c77 s h eq) (add 922 (c114 s h eq) (add 1060 (c140 s h eq) (add 808 (c80 s h eq) (add 937 (c115 s h eq) (add 1066 (c141 s h eq) (add 811 (c83 s h eq) (add 940 (c116 s h eq) (add 2350 (c225 s h eq) (add 943 (c117 s h eq) (add 946 (c118 s h eq) (add 1081 (c142 s h eq) (add 1084 (c143 s h eq) (add 1087 (c144 s h eq) (add 1090 (c145 s h eq) (add 2374 (c227 s h eq) (add 970 (c120 s h eq) (add 844 (c86 s h eq) (add 847 (c89 s h eq) (add 850 (c92 s h eq) (add 979 (c122 s h eq) (add 2518 (c231 s h eq) (add 853 (c94 s h eq) (add 982 (c123 s h eq) (add 856 (c95 s h eq) (add 859 (c96 s h eq) (add 2422 (c229 s h eq) (add 862 (c97 s h eq) (add 991 (c126 s h eq) (add 994 (c129 s h eq) (add 997 (c131 s h eq) (add 1000 (c132 s h eq) (add 874 (c99 s h eq) (add 880 (c101 s h eq) (add 883 (c102 s h eq) (add 1012 (c133 s h eq) (add 1018 (c135 s h eq) (add 886 (c103 s h eq) (add 1015 (c134 s h eq) (add 892 (c105 s h eq) (add 1306 (c147 s h eq) (add 541 (c34 s h eq) (add 544 (c37 s h eq) (add 676 (c61 s h eq) (add 553 (c42 s h eq) (add 1324 (c148 s h eq) (add 556 (c45 s h eq) (add 442 (c12 s h eq) (add 724 (c72 s h eq) (add 460 (c16 s h eq) (add 721 (c69 s h eq) (add 628 (c52 s h eq) (add 490 (c23 s h eq) (add 496 (c26 s h eq) (add 2075 (c222 s h eq) (add 542 (c35 s h eq) (add 2081 (c223 s h eq) (add 545 (c38 s h eq) (add 677 (c62 s h eq) (add 554 (c43 s h eq) (add 443 (c13 s h eq) (add 725 (c73 s h eq) (add 461 (c17 s h eq) (add 722 (c70 s h eq) (add 629 (c53 s h eq) (add 491 (c24 s h eq) (add 497 (c27 s h eq) (add 516 (c31 s h eq) (add 519 (c32 s h eq) (add 648 (c58 s h eq) (add 651 (c59 s h eq) (add 405 (c9 s h eq) (add 540 (c33 s h eq) (add 543 (c36 s h eq) (add 417 (c10 s h eq) (add 546 (c39 s h eq) (add 675 (c60 s h eq) (add 549 (c40 s h eq) (add 678 (c63 s h eq) (add 423 (c11 s h eq) (add 552 (c41 s h eq) (add 681 (c64 s h eq) (add 555 (c44 s h eq) (add 684 (c65 s h eq) (add 558 (c46 s h eq) (add 687 (c66 s h eq) (add 561 (c47 s h eq) (add 564 (c48 s h eq) (add 567 (c49 s h eq) (add 699 (c67 s h eq) (add 450 (c14 s h eq) (add 1989 (c220 s h eq) (add 585 (c50 s h eq) (add 459 (c15 s h eq) (add 1233 (c146 s h eq) (add 462 (c18 s h eq) (add 720 (c68 s h eq) (add 465 (c19 s h eq) (add 723 (c71 s h eq) (add 468 (c20 s h eq) (add 726 (c74 s h eq) (add 471 (c21 s h eq) (add 729 (c75 s h eq) (add 2037 (c221 s h eq) (add 489 (c22 s h eq) (add 495 (c25 s h eq) (add 498 (c28 s h eq) (add 627 (c51 s h eq) (add 639 (c57 s h eq) (add 501 (c29 s h eq) (add 630 (c54 s h eq) (add 633 (c55 s h eq) (add 636 (c56 s h eq) (add 510 (c30 s h eq) (add 1558 (c494 s h eq) (add 1570 (c495 s h eq) (add 1651 (c499 s h eq) (add 1744 (c7 s h) (add 988 (c461 s h eq) (add 919 (c448 s h eq) (add 508 (c404 s h eq) (add 976 (c389 s h eq) (add 898 (c367 s h eq) (add 591 (c362 s h eq) (add 557 (c358 s h eq) (add 835 (c357 s h eq) (add 814 (c356 s h eq) (add 802 (c355 s h eq) (add 513 (c354 s h eq) (add 507 (c353 s h eq) (add 509 (c352 s h eq) (add 813 (c349 s h eq) (add 1281 (c485 s h eq) (add 696 (c366 s h eq) (add 825 (c369 s h eq) (add 603 (c431 s h eq) (add 532 (c491 s h eq) (add 535 (c493 s h eq) (add 894 (c3 s h) (add 895 (c272 s h eq) (add 826 (c504 s h eq) (add 832 (c505 s h eq) (add 838 (c4 s h) (add 448 (c388 s h eq) (add 538 (c1 s h) (add 533 (c466 s h eq) (add 536 (c467 s h eq) (add 539 (c468 s h eq) (add 441 (c470 s h eq) (add 453 (c471 s h eq) (add 531 (c472 s h eq) (add 534 (c473 s h eq) (add 537 (c474 s h eq) (add 449 (c2 s h) (add 447 (c0 s h) (add 0 (c412 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c507 : Cut (present s) (2^1664) (2^1746 ||| 2^801) := propagate (add 1654 (c181 s h eq) (add 1648 (c178 s h eq) (add 1642 (c175 s h eq) (add 1750 (c201 s h eq) (add 1747 (c198 s h eq) (add 1738 (c196 s h eq) (add 1606 (c165 s h eq) (add 1603 (c162 s h eq) (add 1600 (c159 s h eq) (add 1594 (c156 s h eq) (add 1582 (c486 s h eq) (add 1579 (c153 s h eq) (add 1576 (c150 s h eq) (add 1575 (c149 s h eq) (add 1578 (c152 s h eq) (add 1593 (c155 s h eq) (add 1599 (c158 s h eq) (add 1602 (c161 s h eq) (add 1605 (c164 s h eq) (add 1989 (c220 s h eq) (add 1737 (c195 s h eq) (add 2037 (c221 s h eq) (add 1749 (c200 s h eq) (add 1641 (c174 s h eq) (add 1647 (c177 s h eq) (add 1653 (c180 s h eq) (add 789 (c76 s h eq) (add 897 (c107 s h eq) (add 807 (c79 s h eq) (add 810 (c82 s h eq) (add 2349 (c224 s h eq) (add 1233 (c146 s h eq) (add 969 (c119 s h eq) (add 843 (c85 s h eq) (add 846 (c88 s h eq) (add 993 (c128 s h eq) (add 849 (c91 s h eq) (add 987 (c124 s h eq) (add 990 (c125 s h eq) (add 891 (c104 s h eq) (add 873 (c98 s h eq) (add 901 (c109 s h eq) (add 904 (c110 s h eq) (add 1033 (c136 s h eq) (add 907 (c111 s h eq) (add 1036 (c137 s h eq) (add 910 (c112 s h eq) (add 1039 (c138 s h eq) (add 1042 (c139 s h eq) (add 916 (c113 s h eq) (add 790 (c77 s h eq) (add 1306 (c147 s h eq) (add 922 (c114 s h eq) (add 1060 (c140 s h eq) (add 1324 (c148 s h eq) (add 808 (c80 s h eq) (add 937 (c115 s h eq) (add 1066 (c141 s h eq) (add 811 (c83 s h eq) (add 940 (c116 s h eq) (add 2350 (c225 s h eq) (add 943 (c117 s h eq) (add 946 (c118 s h eq) (add 1081 (c142 s h eq) (add 1084 (c143 s h eq) (add 1087 (c144 s h eq) (add 1090 (c145 s h eq) (add 2374 (c227 s h eq) (add 970 (c120 s h eq) (add 844 (c86 s h eq) (add 847 (c89 s h eq) (add 850 (c92 s h eq) (add 979 (c122 s h eq) (add 2518 (c231 s h eq) (add 853 (c94 s h eq) (add 982 (c123 s h eq) (add 856 (c95 s h eq) (add 859 (c96 s h eq) (add 2422 (c229 s h eq) (add 862 (c97 s h eq) (add 991 (c126 s h eq) (add 994 (c129 s h eq) (add 997 (c131 s h eq) (add 1000 (c132 s h eq) (add 874 (c99 s h eq) (add 880 (c101 s h eq) (add 883 (c102 s h eq) (add 1012 (c133 s h eq) (add 1018 (c135 s h eq) (add 886 (c103 s h eq) (add 1015 (c134 s h eq) (add 892 (c105 s h eq) (add 1558 (c494 s h eq) (add 1570 (c495 s h eq) (add 1651 (c499 s h eq) (add 1744 (c7 s h) (add 988 (c461 s h eq) (add 919 (c448 s h eq) (add 976 (c389 s h eq) (add 1743 (c370 s h eq) (add 898 (c367 s h eq) (add 835 (c357 s h eq) (add 814 (c356 s h eq) (add 802 (c355 s h eq) (add 813 (c349 s h eq) (add 1281 (c485 s h eq) (add 1581 (c314 s h eq) (add 1063 (c334 s h eq) (add 1569 (c453 s h eq) (add 1557 (c506 s h eq) (add 1650 (c6 s h) (add 894 (c260 s h eq) (add 895 (c379 s h eq) (add 825 (c3 s h) (add 826 (c329 s h eq) (add 832 (c330 s h eq) (add 838 (c331 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c508 : Cut (present s) 0 (2^1746 ||| 2^801) := propagate (add 1576 (c150 s h eq) (add 1579 (c153 s h eq) (add 2350 (c225 s h eq) (add 1582 (c486 s h eq) (add 1594 (c156 s h eq) (add 1600 (c159 s h eq) (add 1603 (c162 s h eq) (add 1606 (c165 s h eq) (add 2374 (c227 s h eq) (add 1738 (c196 s h eq) (add 2518 (c231 s h eq) (add 1747 (c198 s h eq) (add 2422 (c229 s h eq) (add 1750 (c201 s h eq) (add 1642 (c175 s h eq) (add 1648 (c178 s h eq) (add 1654 (c181 s h eq) (add 1793 (c212 s h eq) (add 1796 (c213 s h eq) (add 1670 (c184 s h eq) (add 1799 (c214 s h eq) (add 1673 (c185 s h eq) (add 1676 (c186 s h eq) (add 1679 (c187 s h eq) (add 1685 (c188 s h eq) (add 1688 (c189 s h eq) (add 2075 (c222 s h eq) (add 1691 (c190 s h eq) (add 1694 (c191 s h eq) (add 2081 (c223 s h eq) (add 1697 (c192 s h eq) (add 1700 (c193 s h eq) (add 1829 (c215 s h eq) (add 1703 (c194 s h eq) (add 1577 (c151 s h eq) (add 1835 (c216 s h eq) (add 1580 (c154 s h eq) (add 2351 (c226 s h eq) (add 1838 (c217 s h eq) (add 1841 (c218 s h eq) (add 1844 (c484 s h eq) (add 1847 (c219 s h eq) (add 1595 (c157 s h eq) (add 1601 (c160 s h eq) (add 1604 (c163 s h eq) (add 1607 (c166 s h eq) (add 1739 (c197 s h eq) (add 1613 (c167 s h eq) (add 1616 (c168 s h eq) (add 2531 (c232 s h eq) (add 2387 (c228 s h eq) (add 1619 (c169 s h eq) (add 1748 (c199 s h eq) (add 1622 (c170 s h eq) (add 1751 (c202 s h eq) (add 1625 (c171 s h eq) (add 1628 (c172 s h eq) (add 1757 (c203 s h eq) (add 2435 (c230 s h eq) (add 1631 (c173 s h eq) (add 1760 (c204 s h eq) (add 1790 (c211 s h eq) (add 1763 (c205 s h eq) (add 1766 (c206 s h eq) (add 1769 (c207 s h eq) (add 1643 (c176 s h eq) (add 1649 (c179 s h eq) (add 1787 (c210 s h eq) (add 1781 (c208 s h eq) (add 1655 (c182 s h eq) (add 1784 (c209 s h eq) (add 1661 (c183 s h eq) (add 789 (c76 s h eq) (add 897 (c107 s h eq) (add 807 (c79 s h eq) (add 810 (c82 s h eq) (add 1233 (c146 s h eq) (add 969 (c119 s h eq) (add 843 (c85 s h eq) (add 846 (c88 s h eq) (add 993 (c128 s h eq) (add 849 (c91 s h eq) (add 987 (c124 s h eq) (add 990 (c125 s h eq) (add 891 (c104 s h eq) (add 873 (c98 s h eq) (add 1575 (c149 s h eq) (add 1578 (c152 s h eq) (add 2349 (c224 s h eq) (add 1593 (c155 s h eq) (add 1599 (c158 s h eq) (add 1602 (c161 s h eq) (add 1605 (c164 s h eq) (add 1989 (c220 s h eq) (add 1737 (c195 s h eq) (add 2037 (c221 s h eq) (add 1749 (c200 s h eq) (add 1641 (c174 s h eq) (add 1647 (c177 s h eq) (add 1653 (c180 s h eq) (add 1281 (c485 s h eq) (add 1558 (c494 s h eq) (add 1570 (c495 s h eq) (add 1651 (c499 s h eq) (add 1744 (c7 s h) (add 813 (c349 s h eq) (add 815 (c351 s h eq) (add 1743 (c370 s h eq) (add 1745 (c376 s h eq) (add 1832 (c377 s h eq) (add 1559 (c500 s h eq) (add 1571 (c501 s h eq) (add 1583 (c502 s h eq) (add 1652 (c503 s h eq) (add 1664 (c507 s h eq) (add 1667 (c8 s h) (add 1581 (c315 s h eq) (add 825 (c327 s h eq) (add 1557 (c385 s h eq) (add 1569 (c454 s h eq) (add 894 (c3 s h) (add 1650 (c6 s h) (add 0 (c260 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c509 : Cut (present s) 0 (2^801) := propagate (add 789 (c76 s h eq) (add 897 (c107 s h eq) (add 807 (c79 s h eq) (add 810 (c82 s h eq) (add 2349 (c224 s h eq) (add 1233 (c146 s h eq) (add 969 (c119 s h eq) (add 843 (c85 s h eq) (add 846 (c88 s h eq) (add 993 (c128 s h eq) (add 849 (c91 s h eq) (add 987 (c124 s h eq) (add 990 (c125 s h eq) (add 891 (c104 s h eq) (add 873 (c98 s h eq) (add 1576 (c150 s h eq) (add 1579 (c153 s h eq) (add 2350 (c225 s h eq) (add 1582 (c486 s h eq) (add 1594 (c156 s h eq) (add 1600 (c159 s h eq) (add 1603 (c162 s h eq) (add 1606 (c165 s h eq) (add 2374 (c227 s h eq) (add 1738 (c196 s h eq) (add 2518 (c231 s h eq) (add 1747 (c198 s h eq) (add 2422 (c229 s h eq) (add 1750 (c201 s h eq) (add 1642 (c175 s h eq) (add 1648 (c178 s h eq) (add 1654 (c181 s h eq) (add 1793 (c212 s h eq) (add 1796 (c213 s h eq) (add 1670 (c184 s h eq) (add 1799 (c214 s h eq) (add 1673 (c185 s h eq) (add 1676 (c186 s h eq) (add 1679 (c187 s h eq) (add 1685 (c188 s h eq) (add 1688 (c189 s h eq) (add 2075 (c222 s h eq) (add 1691 (c190 s h eq) (add 1694 (c191 s h eq) (add 2081 (c223 s h eq) (add 1697 (c192 s h eq) (add 1700 (c193 s h eq) (add 1829 (c215 s h eq) (add 1703 (c194 s h eq) (add 1577 (c151 s h eq) (add 1835 (c216 s h eq) (add 1580 (c154 s h eq) (add 2351 (c226 s h eq) (add 1838 (c217 s h eq) (add 1841 (c218 s h eq) (add 1844 (c484 s h eq) (add 1847 (c219 s h eq) (add 1595 (c157 s h eq) (add 1601 (c160 s h eq) (add 1604 (c163 s h eq) (add 1607 (c166 s h eq) (add 1739 (c197 s h eq) (add 1613 (c167 s h eq) (add 1616 (c168 s h eq) (add 2531 (c232 s h eq) (add 2387 (c228 s h eq) (add 1619 (c169 s h eq) (add 1748 (c199 s h eq) (add 1622 (c170 s h eq) (add 1751 (c202 s h eq) (add 1625 (c171 s h eq) (add 1628 (c172 s h eq) (add 1757 (c203 s h eq) (add 2435 (c230 s h eq) (add 1631 (c173 s h eq) (add 1760 (c204 s h eq) (add 1790 (c211 s h eq) (add 1763 (c205 s h eq) (add 1766 (c206 s h eq) (add 1769 (c207 s h eq) (add 1643 (c176 s h eq) (add 1649 (c179 s h eq) (add 1787 (c210 s h eq) (add 1781 (c208 s h eq) (add 1655 (c182 s h eq) (add 1784 (c209 s h eq) (add 1661 (c183 s h eq) (add 1746 (c508 s h eq) (add 813 (c253 s h eq) (add 1281 (c283 s h eq) (add 894 (c344 s h eq) (add 1745 (c347 s h eq) (add 1832 (c348 s h eq) (add 1744 (c371 s h eq) (add 825 (c3 s h) (add 1558 (c239 s h eq) (add 1570 (c285 s h eq) (add 1559 (c325 s h eq) (add 1571 (c326 s h eq) (add 1667 (c327 s h eq) (add 1651 (c7 s h) (add 1652 (c307 s h eq) (add 1583 (c345 s h eq) (add 1664 (c346 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c510 : Cut (present s) (2^1650) 0 := propagate (add 801 (c509 s h eq) (add 0 (c247 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c511 : Cut (present s) (2^1743) 0 := propagate (add 801 (c509 s h eq) (add 0 (c248 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c512 : Cut (present s) (2^1746) 0 := propagate (add 801 (c509 s h eq) (add 0 (c249 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c513 : Cut (present s) (2^1832) 0 := propagate (add 801 (c509 s h eq) (add 0 (c319 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c514 : Cut (present s) (2^1281) 0 := propagate (add 801 (c509 s h eq) (add 0 (c363 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c515 : Cut (present s) (2^838 ||| 2^1557) 0 := propagate (add 1654 (c181 s h eq) (add 1648 (c178 s h eq) (add 1642 (c175 s h eq) (add 1750 (c201 s h eq) (add 2422 (c229 s h eq) (add 1747 (c198 s h eq) (add 2518 (c231 s h eq) (add 1738 (c196 s h eq) (add 2374 (c227 s h eq) (add 1606 (c165 s h eq) (add 1603 (c162 s h eq) (add 1600 (c159 s h eq) (add 1594 (c156 s h eq) (add 1582 (c486 s h eq) (add 2350 (c225 s h eq) (add 1579 (c153 s h eq) (add 1576 (c150 s h eq) (add 1281 (c514 s h eq) (add 801 (c509 s h eq) (add 1306 (c147 s h eq) (add 541 (c34 s h eq) (add 544 (c37 s h eq) (add 676 (c61 s h eq) (add 553 (c42 s h eq) (add 1324 (c148 s h eq) (add 556 (c45 s h eq) (add 442 (c12 s h eq) (add 724 (c72 s h eq) (add 460 (c16 s h eq) (add 721 (c69 s h eq) (add 628 (c52 s h eq) (add 490 (c23 s h eq) (add 496 (c26 s h eq) (add 557 (c380 s h eq) (add 603 (c431 s h eq) (add 1558 (c241 s h eq) (add 1651 (c302 s h eq) (add 1570 (c298 s h eq) (add 1744 (c7 s h) (add 513 (c354 s h eq) (add 696 (c366 s h eq) (add 507 (c353 s h eq) (add 591 (c362 s h eq) (add 509 (c352 s h eq) (add 535 (c493 s h eq) (add 532 (c491 s h eq) (add 508 (c404 s h eq) (add 448 (c388 s h eq) (add 538 (c477 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c516 : Cut (present s) (2^1557) 0 := propagate (add 801 (c509 s h eq) (add 1576 (c150 s h eq) (add 1579 (c153 s h eq) (add 1582 (c486 s h eq) (add 1594 (c156 s h eq) (add 1600 (c159 s h eq) (add 1603 (c162 s h eq) (add 1606 (c165 s h eq) (add 1738 (c196 s h eq) (add 1747 (c198 s h eq) (add 1750 (c201 s h eq) (add 1642 (c175 s h eq) (add 1648 (c178 s h eq) (add 1654 (c181 s h eq) (add 1281 (c514 s h eq) (add 901 (c109 s h eq) (add 904 (c110 s h eq) (add 1033 (c136 s h eq) (add 907 (c111 s h eq) (add 1036 (c137 s h eq) (add 910 (c112 s h eq) (add 1039 (c138 s h eq) (add 1042 (c139 s h eq) (add 916 (c113 s h eq) (add 790 (c77 s h eq) (add 1306 (c147 s h eq) (add 922 (c114 s h eq) (add 1060 (c140 s h eq) (add 1324 (c148 s h eq) (add 808 (c80 s h eq) (add 937 (c115 s h eq) (add 1066 (c141 s h eq) (add 811 (c83 s h eq) (add 940 (c116 s h eq) (add 2350 (c225 s h eq) (add 943 (c117 s h eq) (add 946 (c118 s h eq) (add 1081 (c142 s h eq) (add 1084 (c143 s h eq) (add 1087 (c144 s h eq) (add 1090 (c145 s h eq) (add 2374 (c227 s h eq) (add 970 (c120 s h eq) (add 844 (c86 s h eq) (add 847 (c89 s h eq) (add 850 (c92 s h eq) (add 979 (c122 s h eq) (add 2518 (c231 s h eq) (add 853 (c94 s h eq) (add 982 (c123 s h eq) (add 856 (c95 s h eq) (add 859 (c96 s h eq) (add 2422 (c229 s h eq) (add 862 (c97 s h eq) (add 991 (c126 s h eq) (add 994 (c129 s h eq) (add 997 (c131 s h eq) (add 1000 (c132 s h eq) (add 874 (c99 s h eq) (add 880 (c101 s h eq) (add 883 (c102 s h eq) (add 1012 (c133 s h eq) (add 1018 (c135 s h eq) (add 886 (c103 s h eq) (add 1015 (c134 s h eq) (add 892 (c105 s h eq) (add 899 (c108 s h eq) (add 791 (c78 s h eq) (add 809 (c81 s h eq) (add 812 (c84 s h eq) (add 2351 (c226 s h eq) (add 2531 (c232 s h eq) (add 971 (c121 s h eq) (add 845 (c87 s h eq) (add 848 (c90 s h eq) (add 2387 (c228 s h eq) (add 851 (c93 s h eq) (add 2435 (c230 s h eq) (add 995 (c130 s h eq) (add 992 (c127 s h eq) (add 893 (c106 s h eq) (add 875 (c100 s h eq) (add 1558 (c241 s h eq) (add 1651 (c302 s h eq) (add 696 (c366 s h eq) (add 557 (c380 s h eq) (add 1063 (c390 s h eq) (add 827 (c393 s h eq) (add 603 (c431 s h eq) (add 814 (c443 s h eq) (add 1570 (c298 s h eq) (add 802 (c442 s h eq) (add 803 (c417 s h eq) (add 1744 (c7 s h) (add 815 (c351 s h eq) (add 509 (c352 s h eq) (add 507 (c353 s h eq) (add 513 (c354 s h eq) (add 835 (c357 s h eq) (add 591 (c362 s h eq) (add 898 (c367 s h eq) (add 976 (c389 s h eq) (add 508 (c404 s h eq) (add 919 (c448 s h eq) (add 988 (c461 s h eq) (add 532 (c491 s h eq) (add 535 (c493 s h eq) (add 826 (c504 s h eq) (add 832 (c505 s h eq) (add 838 (c515 s h eq) (add 895 (c4 s h) (add 989 (c447 s h eq) (add 896 (c458 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c517 : Cut (present s) (2^1569) 0 := propagate (add 801 (c509 s h eq) (add 1576 (c150 s h eq) (add 1579 (c153 s h eq) (add 2350 (c225 s h eq) (add 1582 (c486 s h eq) (add 1594 (c156 s h eq) (add 1600 (c159 s h eq) (add 1603 (c162 s h eq) (add 1606 (c165 s h eq) (add 2374 (c227 s h eq) (add 1738 (c196 s h eq) (add 2518 (c231 s h eq) (add 1747 (c198 s h eq) (add 2422 (c229 s h eq) (add 1750 (c201 s h eq) (add 1642 (c175 s h eq) (add 1648 (c178 s h eq) (add 1654 (c181 s h eq) (add 1793 (c212 s h eq) (add 1796 (c213 s h eq) (add 1670 (c184 s h eq) (add 1799 (c214 s h eq) (add 1673 (c185 s h eq) (add 1676 (c186 s h eq) (add 1679 (c187 s h eq) (add 1685 (c188 s h eq) (add 1688 (c189 s h eq) (add 2075 (c222 s h eq) (add 1691 (c190 s h eq) (add 1694 (c191 s h eq) (add 2081 (c223 s h eq) (add 1697 (c192 s h eq) (add 1700 (c193 s h eq) (add 1829 (c215 s h eq) (add 1703 (c194 s h eq) (add 1832 (c513 s h eq) (add 1577 (c151 s h eq) (add 1835 (c216 s h eq) (add 1580 (c154 s h eq) (add 2351 (c226 s h eq) (add 1838 (c217 s h eq) (add 1841 (c218 s h eq) (add 1844 (c484 s h eq) (add 1847 (c219 s h eq) (add 1595 (c157 s h eq) (add 1601 (c160 s h eq) (add 1604 (c163 s h eq) (add 1607 (c166 s h eq) (add 1739 (c197 s h eq) (add 1613 (c167 s h eq) (add 1616 (c168 s h eq) (add 2531 (c232 s h eq) (add 2387 (c228 s h eq) (add 1619 (c169 s h eq) (add 1748 (c199 s h eq) (add 1622 (c170 s h eq) (add 1751 (c202 s h eq) (add 1625 (c171 s h eq) (add 1628 (c172 s h eq) (add 1757 (c203 s h eq) (add 2435 (c230 s h eq) (add 1631 (c173 s h eq) (add 1760 (c204 s h eq) (add 1790 (c211 s h eq) (add 1763 (c205 s h eq) (add 1766 (c206 s h eq) (add 1769 (c207 s h eq) (add 1643 (c176 s h eq) (add 1649 (c179 s h eq) (add 1787 (c210 s h eq) (add 1781 (c208 s h eq) (add 1655 (c182 s h eq) (add 1784 (c209 s h eq) (add 1661 (c183 s h eq) (add 1558 (c245 s h eq) (add 1570 (c289 s h eq) (add 1651 (c303 s h eq) (add 1571 (c450 s h eq) (add 1583 (c451 s h eq) (add 1652 (c452 s h eq) (add 1664 (c453 s h eq) (add 1667 (c454 s h eq) (add 1559 (c449 s h eq) (add 1744 (c7 s h) (add 1745 (c8 s h) (add 0 (c376 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c518 : Cut (present s) 0 (2^1581) := propagate (add 1569 (c517 s h eq) (add 1653 (c180 s h eq) (add 1647 (c177 s h eq) (add 1641 (c174 s h eq) (add 1749 (c200 s h eq) (add 2037 (c221 s h eq) (add 1746 (c512 s h eq) (add 1737 (c195 s h eq) (add 1989 (c220 s h eq) (add 1605 (c164 s h eq) (add 1602 (c161 s h eq) (add 1599 (c158 s h eq) (add 1593 (c155 s h eq) (add 1650 (c510 s h eq) (add 2349 (c224 s h eq) (add 1578 (c152 s h eq) (add 1575 (c149 s h eq) (add 1743 (c511 s h eq) (add 1557 (c516 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c519 : Cut (present s) (2^1558) 0 := propagate (add 1581 (c518 s h eq) (add 801 (c509 s h eq) (add 0 (c246 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c520 : Cut (present s) (2^1570) 0 := propagate (add 1581 (c518 s h eq) (add 0 (c290 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c521 : Cut (present s) (2^815) 0 := propagate (add 1581 (c518 s h eq) (add 0 (c311 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c522 : Cut (present s) (2^1571) 0 := propagate (add 1581 (c518 s h eq) (add 0 (c312 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c523 : Cut (present s) (2^1583) 0 := propagate (add 1581 (c518 s h eq) (add 0 (c313 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c524 : Cut (present s) (2^1664) 0 := propagate (add 1581 (c518 s h eq) (add 0 (c314 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c525 : Cut (present s) (2^1667) 0 := propagate (add 1581 (c518 s h eq) (add 0 (c315 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c526 : Cut (present s) (2^441) 0 := propagate (add 1581 (c518 s h eq) (add 0 (c318 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c527 : Cut (present s) (2^539) 0 := propagate (add 1581 (c518 s h eq) (add 0 (c368 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c528 : Cut (present s) (2^989) 0 := propagate (add 1581 (c518 s h eq) (add 0 (c424 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c529 : Cut (present s) (2^591) 0 := propagate (add 1581 (c518 s h eq) (add 0 (c429 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c530 : Cut (present s) (2^538) 0 := propagate (add 1581 (c518 s h eq) (add 0 (c469 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c531 : Cut (present s) (2^1559) 0 := propagate (add 1581 (c518 s h eq) (add 801 (c509 s h eq) (add 0 (c456 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c532 : Cut (present s) (2^803) 0 := propagate (add 1581 (c518 s h eq) (add 801 (c509 s h eq) (add 0 (c418 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c533 : Cut (present s) (2^533 ||| 2^1744) 0 := propagate (add 496 (c26 s h eq) (add 490 (c23 s h eq) (add 628 (c52 s h eq) (add 721 (c69 s h eq) (add 460 (c16 s h eq) (add 724 (c72 s h eq) (add 442 (c12 s h eq) (add 556 (c45 s h eq) (add 1324 (c148 s h eq) (add 553 (c42 s h eq) (add 676 (c61 s h eq) (add 544 (c37 s h eq) (add 541 (c34 s h eq) (add 1661 (c183 s h eq) (add 1784 (c209 s h eq) (add 1655 (c182 s h eq) (add 1781 (c208 s h eq) (add 1787 (c210 s h eq) (add 1649 (c179 s h eq) (add 1643 (c176 s h eq) (add 1769 (c207 s h eq) (add 1766 (c206 s h eq) (add 1763 (c205 s h eq) (add 1790 (c211 s h eq) (add 1760 (c204 s h eq) (add 1631 (c173 s h eq) (add 1757 (c203 s h eq) (add 1628 (c172 s h eq) (add 1625 (c171 s h eq) (add 1751 (c202 s h eq) (add 1622 (c170 s h eq) (add 1748 (c199 s h eq) (add 1619 (c169 s h eq) (add 1616 (c168 s h eq) (add 1613 (c167 s h eq) (add 1739 (c197 s h eq) (add 1607 (c166 s h eq) (add 1604 (c163 s h eq) (add 1601 (c160 s h eq) (add 1595 (c157 s h eq) (add 1847 (c219 s h eq) (add 1844 (c484 s h eq) (add 1841 (c218 s h eq) (add 1559 (c531 s h eq) (add 1838 (c217 s h eq) (add 1580 (c154 s h eq) (add 1835 (c216 s h eq) (add 1577 (c151 s h eq) (add 1832 (c513 s h eq) (add 1703 (c194 s h eq) (add 1829 (c215 s h eq) (add 1700 (c193 s h eq) (add 1583 (c523 s h eq) (add 1697 (c192 s h eq) (add 2081 (c223 s h eq) (add 1694 (c191 s h eq) (add 1691 (c190 s h eq) (add 2075 (c222 s h eq) (add 1688 (c189 s h eq) (add 1571 (c522 s h eq) (add 1685 (c188 s h eq) (add 1679 (c187 s h eq) (add 1676 (c186 s h eq) (add 1673 (c185 s h eq) (add 1799 (c214 s h eq) (add 1670 (c184 s h eq) (add 1796 (c213 s h eq) (add 1664 (c524 s h eq) (add 1793 (c212 s h eq) (add 1667 (c525 s h eq) (add 875 (c100 s h eq) (add 893 (c106 s h eq) (add 992 (c127 s h eq) (add 995 (c130 s h eq) (add 2435 (c230 s h eq) (add 851 (c93 s h eq) (add 2387 (c228 s h eq) (add 848 (c90 s h eq) (add 845 (c87 s h eq) (add 971 (c121 s h eq) (add 2531 (c232 s h eq) (add 989 (c528 s h eq) (add 2351 (c226 s h eq) (add 812 (c84 s h eq) (add 809 (c81 s h eq) (add 815 (c521 s h eq) (add 791 (c78 s h eq) (add 899 (c108 s h eq) (add 803 (c532 s h eq) (add 1306 (c147 s h eq) (add 538 (c530 s h eq) (add 516 (c31 s h eq) (add 519 (c32 s h eq) (add 648 (c58 s h eq) (add 651 (c59 s h eq) (add 405 (c9 s h eq) (add 441 (c526 s h eq) (add 540 (c33 s h eq) (add 543 (c36 s h eq) (add 417 (c10 s h eq) (add 546 (c39 s h eq) (add 675 (c60 s h eq) (add 549 (c40 s h eq) (add 678 (c63 s h eq) (add 423 (c11 s h eq) (add 552 (c41 s h eq) (add 681 (c64 s h eq) (add 555 (c44 s h eq) (add 684 (c65 s h eq) (add 558 (c46 s h eq) (add 687 (c66 s h eq) (add 1281 (c514 s h eq) (add 561 (c47 s h eq) (add 564 (c48 s h eq) (add 567 (c49 s h eq) (add 699 (c67 s h eq) (add 591 (c529 s h eq) (add 450 (c14 s h eq) (add 1989 (c220 s h eq) (add 585 (c50 s h eq) (add 459 (c15 s h eq) (add 1233 (c146 s h eq) (add 462 (c18 s h eq) (add 720 (c68 s h eq) (add 465 (c19 s h eq) (add 723 (c71 s h eq) (add 468 (c20 s h eq) (add 726 (c74 s h eq) (add 471 (c21 s h eq) (add 729 (c75 s h eq) (add 2037 (c221 s h eq) (add 489 (c22 s h eq) (add 495 (c25 s h eq) (add 498 (c28 s h eq) (add 627 (c51 s h eq) (add 639 (c57 s h eq) (add 501 (c29 s h eq) (add 630 (c54 s h eq) (add 633 (c55 s h eq) (add 636 (c56 s h eq) (add 510 (c30 s h eq) (add 508 (c404 s h eq) (add 557 (c358 s h eq) (add 1745 (c376 s h eq) (add 1652 (c8 s h) (add 896 (c421 s h eq) (add 827 (c5 s h) (add 603 (c364 s h eq) (add 513 (c354 s h eq) (add 509 (c352 s h eq) (add 507 (c353 s h eq) (add 696 (c365 s h eq) (add 532 (c491 s h eq) (add 535 (c493 s h eq) (add 448 (c1 s h) (add 453 (c237 s h eq) (add 447 (c236 s h eq) (add 531 (c359 s h eq) (add 537 (c361 s h eq) (add 534 (c360 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c534 : Cut (present s) (2^1744) 0 := propagate (add 1667 (c525 s h eq) (add 1793 (c212 s h eq) (add 1664 (c524 s h eq) (add 1796 (c213 s h eq) (add 1670 (c184 s h eq) (add 1799 (c214 s h eq) (add 1673 (c185 s h eq) (add 1676 (c186 s h eq) (add 1679 (c187 s h eq) (add 1685 (c188 s h eq) (add 1571 (c522 s h eq) (add 1688 (c189 s h eq) (add 1691 (c190 s h eq) (add 1694 (c191 s h eq) (add 1697 (c192 s h eq) (add 1583 (c523 s h eq) (add 1700 (c193 s h eq) (add 1829 (c215 s h eq) (add 1703 (c194 s h eq) (add 1832 (c513 s h eq) (add 1577 (c151 s h eq) (add 1835 (c216 s h eq) (add 1580 (c154 s h eq) (add 1838 (c217 s h eq) (add 1559 (c531 s h eq) (add 1841 (c218 s h eq) (add 1844 (c484 s h eq) (add 1847 (c219 s h eq) (add 1595 (c157 s h eq) (add 1601 (c160 s h eq) (add 1604 (c163 s h eq) (add 1607 (c166 s h eq) (add 1739 (c197 s h eq) (add 1613 (c167 s h eq) (add 1616 (c168 s h eq) (add 1619 (c169 s h eq) (add 1748 (c199 s h eq) (add 1622 (c170 s h eq) (add 1751 (c202 s h eq) (add 1625 (c171 s h eq) (add 1628 (c172 s h eq) (add 1757 (c203 s h eq) (add 1631 (c173 s h eq) (add 1760 (c204 s h eq) (add 1790 (c211 s h eq) (add 1763 (c205 s h eq) (add 1766 (c206 s h eq) (add 1769 (c207 s h eq) (add 1643 (c176 s h eq) (add 1649 (c179 s h eq) (add 1787 (c210 s h eq) (add 1781 (c208 s h eq) (add 1655 (c182 s h eq) (add 1784 (c209 s h eq) (add 1661 (c183 s h eq) (add 803 (c532 s h eq) (add 899 (c108 s h eq) (add 791 (c78 s h eq) (add 815 (c521 s h eq) (add 809 (c81 s h eq) (add 812 (c84 s h eq) (add 2351 (c226 s h eq) (add 989 (c528 s h eq) (add 2531 (c232 s h eq) (add 971 (c121 s h eq) (add 845 (c87 s h eq) (add 848 (c90 s h eq) (add 2387 (c228 s h eq) (add 851 (c93 s h eq) (add 2435 (c230 s h eq) (add 995 (c130 s h eq) (add 992 (c127 s h eq) (add 893 (c106 s h eq) (add 875 (c100 s h eq) (add 538 (c530 s h eq) (add 1306 (c147 s h eq) (add 541 (c34 s h eq) (add 544 (c37 s h eq) (add 676 (c61 s h eq) (add 553 (c42 s h eq) (add 1324 (c148 s h eq) (add 556 (c45 s h eq) (add 442 (c12 s h eq) (add 724 (c72 s h eq) (add 460 (c16 s h eq) (add 721 (c69 s h eq) (add 628 (c52 s h eq) (add 490 (c23 s h eq) (add 496 (c26 s h eq) (add 2075 (c222 s h eq) (add 539 (c527 s h eq) (add 542 (c35 s h eq) (add 2081 (c223 s h eq) (add 545 (c38 s h eq) (add 677 (c62 s h eq) (add 554 (c43 s h eq) (add 443 (c13 s h eq) (add 725 (c73 s h eq) (add 461 (c17 s h eq) (add 722 (c70 s h eq) (add 629 (c53 s h eq) (add 491 (c24 s h eq) (add 497 (c27 s h eq) (add 516 (c31 s h eq) (add 519 (c32 s h eq) (add 648 (c58 s h eq) (add 651 (c59 s h eq) (add 405 (c9 s h eq) (add 441 (c526 s h eq) (add 540 (c33 s h eq) (add 543 (c36 s h eq) (add 417 (c10 s h eq) (add 546 (c39 s h eq) (add 675 (c60 s h eq) (add 549 (c40 s h eq) (add 678 (c63 s h eq) (add 423 (c11 s h eq) (add 552 (c41 s h eq) (add 681 (c64 s h eq) (add 555 (c44 s h eq) (add 684 (c65 s h eq) (add 558 (c46 s h eq) (add 687 (c66 s h eq) (add 1281 (c514 s h eq) (add 561 (c47 s h eq) (add 564 (c48 s h eq) (add 567 (c49 s h eq) (add 699 (c67 s h eq) (add 591 (c529 s h eq) (add 450 (c14 s h eq) (add 1989 (c220 s h eq) (add 585 (c50 s h eq) (add 459 (c15 s h eq) (add 1233 (c146 s h eq) (add 462 (c18 s h eq) (add 720 (c68 s h eq) (add 465 (c19 s h eq) (add 723 (c71 s h eq) (add 468 (c20 s h eq) (add 726 (c74 s h eq) (add 471 (c21 s h eq) (add 729 (c75 s h eq) (add 2037 (c221 s h eq) (add 489 (c22 s h eq) (add 495 (c25 s h eq) (add 498 (c28 s h eq) (add 627 (c51 s h eq) (add 639 (c57 s h eq) (add 501 (c29 s h eq) (add 630 (c54 s h eq) (add 633 (c55 s h eq) (add 636 (c56 s h eq) (add 510 (c30 s h eq) (add 509 (c352 s h eq) (add 507 (c353 s h eq) (add 513 (c354 s h eq) (add 557 (c358 s h eq) (add 1745 (c376 s h eq) (add 508 (c404 s h eq) (add 1652 (c8 s h) (add 896 (c421 s h eq) (add 827 (c5 s h) (add 603 (c364 s h eq) (add 696 (c365 s h eq) (add 449 (c392 s h eq) (add 532 (c491 s h eq) (add 535 (c493 s h eq) (add 448 (c1 s h) (add 447 (c236 s h eq) (add 453 (c237 s h eq) (add 533 (c533 s h eq) (add 536 (c2 s h) (add 534 (c340 s h eq) (add 537 (c341 s h eq) (add 531 (c339 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c535 : Cut (present s) 0 (2^1651) := propagate (add 1744 (c534 s h eq) (add 1654 (c181 s h eq) (add 1648 (c178 s h eq) (add 1642 (c175 s h eq) (add 1750 (c201 s h eq) (add 2422 (c229 s h eq) (add 1747 (c198 s h eq) (add 2518 (c231 s h eq) (add 1738 (c196 s h eq) (add 2374 (c227 s h eq) (add 1606 (c165 s h eq) (add 1603 (c162 s h eq) (add 1600 (c159 s h eq) (add 1594 (c156 s h eq) (add 1582 (c486 s h eq) (add 2350 (c225 s h eq) (add 1579 (c153 s h eq) (add 1576 (c150 s h eq) (add 1570 (c520 s h eq) (add 1558 (c519 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c536 : Cut (present s) (2^1652) 0 := propagate (add 1651 (c535 s h eq) (add 0 (c307 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c537 : Cut (present s) (2^1745) 0 := propagate (add 1651 (c535 s h eq) (add 1581 (c518 s h eq) (add 0 (c316 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c538 : Cut (present s) 0 0 := propagate (add 1745 (c537 s h eq) (add 1652 (c536 s h eq) (add 1661 (c183 s h eq) (add 1784 (c209 s h eq) (add 1655 (c182 s h eq) (add 1781 (c208 s h eq) (add 1787 (c210 s h eq) (add 1649 (c179 s h eq) (add 1643 (c176 s h eq) (add 1769 (c207 s h eq) (add 1766 (c206 s h eq) (add 1763 (c205 s h eq) (add 1790 (c211 s h eq) (add 1760 (c204 s h eq) (add 1631 (c173 s h eq) (add 2435 (c230 s h eq) (add 1757 (c203 s h eq) (add 1628 (c172 s h eq) (add 1625 (c171 s h eq) (add 1751 (c202 s h eq) (add 1622 (c170 s h eq) (add 1748 (c199 s h eq) (add 1619 (c169 s h eq) (add 2387 (c228 s h eq) (add 2531 (c232 s h eq) (add 1616 (c168 s h eq) (add 1613 (c167 s h eq) (add 1739 (c197 s h eq) (add 1607 (c166 s h eq) (add 1604 (c163 s h eq) (add 1601 (c160 s h eq) (add 1595 (c157 s h eq) (add 1847 (c219 s h eq) (add 1844 (c484 s h eq) (add 1841 (c218 s h eq) (add 1559 (c531 s h eq) (add 1838 (c217 s h eq) (add 2351 (c226 s h eq) (add 1580 (c154 s h eq) (add 1835 (c216 s h eq) (add 1577 (c151 s h eq) (add 1832 (c513 s h eq) (add 1703 (c194 s h eq) (add 1829 (c215 s h eq) (add 1700 (c193 s h eq) (add 1583 (c523 s h eq) (add 1697 (c192 s h eq) (add 2081 (c223 s h eq) (add 1694 (c191 s h eq) (add 1691 (c190 s h eq) (add 2075 (c222 s h eq) (add 1688 (c189 s h eq) (add 1571 (c522 s h eq) (add 1685 (c188 s h eq) (add 1679 (c187 s h eq) (add 1676 (c186 s h eq) (add 1673 (c185 s h eq) (add 1799 (c214 s h eq) (add 1670 (c184 s h eq) (add 1796 (c213 s h eq) (add 1664 (c524 s h eq) (add 1793 (c212 s h eq) (add 1667 (c525 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
theorem close : False := c538 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch3x29
