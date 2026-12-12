module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch3x33
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 3) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 17214091328)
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
include s h in
private theorem c9 : Cut (present s) 0 81910664856788268271815031975074533599877321035447224112384349214268599008444705709598328261829059707392 := bareCut s h 0 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^9) 0 := oneCut s h eq 9 4696 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^15) 0 := oneCut s h eq 15 4696 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^18) 0 := oneCut s h eq 18 4696 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^21) 0 := oneCut s h eq 21 4696 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^36) 0 := oneCut s h eq 36 5132 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^72) 0 := oneCut s h eq 72 5144 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^75) 0 := oneCut s h eq 75 5656 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^78) 0 := oneCut s h eq 78 5656 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^84) 0 := oneCut s h eq 84 5132 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^87) 0 := oneCut s h eq 87 5148 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^90) 0 := oneCut s h eq 90 5148 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^93) 0 := oneCut s h eq 93 5148 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^99) 0 := oneCut s h eq 99 4696 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^102) 0 := oneCut s h eq 102 4696 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^105) 0 := oneCut s h eq 105 4696 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^108) 0 := oneCut s h eq 108 4696 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^111) 0 := oneCut s h eq 111 4696 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^114) 0 := oneCut s h eq 114 4696 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^117) 0 := oneCut s h eq 117 4696 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^132) 0 := oneCut s h eq 132 5132 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^135) 0 := oneCut s h eq 135 5164 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^138) 0 := oneCut s h eq 138 4142 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^141) 0 := oneCut s h eq 141 4142 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^156) 0 := oneCut s h eq 156 5412 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^162) 0 := oneCut s h eq 162 5158 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^165) 0 := oneCut s h eq 165 5158 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^168) 0 := oneCut s h eq 168 5656 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^171) 0 := oneCut s h eq 171 5656 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^174) 0 := oneCut s h eq 174 5656 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^180) 0 := oneCut s h eq 180 4156 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^183) 0 := oneCut s h eq 183 4156 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^186) 0 := oneCut s h eq 186 4142 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^189) 0 := oneCut s h eq 189 4142 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^195) 0 := oneCut s h eq 195 5121 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^198) 0 := oneCut s h eq 198 5123 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^201) 0 := oneCut s h eq 201 5123 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^213) 0 := oneCut s h eq 213 5123 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^225) 0 := oneCut s h eq 225 5123 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^237) 0 := oneCut s h eq 237 5187 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^240) 0 := oneCut s h eq 240 80 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^243) 0 := oneCut s h eq 243 80 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^246) 0 := oneCut s h eq 246 80 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^249) 0 := oneCut s h eq 249 80 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^252) 0 := oneCut s h eq 252 80 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^255) 0 := oneCut s h eq 255 80 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^258) 0 := oneCut s h eq 258 80 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^261) 0 := oneCut s h eq 261 80 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^264) 0 := oneCut s h eq 264 80 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^267) 0 := oneCut s h eq 267 80 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^270) 0 := oneCut s h eq 270 80 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^273) 0 := oneCut s h eq 273 80 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^276) 0 := oneCut s h eq 276 80 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^279) 0 := oneCut s h eq 279 80 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^282) 0 := oneCut s h eq 282 80 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^285) 0 := oneCut s h eq 285 80 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^288) 0 := oneCut s h eq 288 5123 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^291) 0 := oneCut s h eq 291 5123 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^294) 0 := oneCut s h eq 294 5123 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^297) 0 := oneCut s h eq 297 5123 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^300) 0 := oneCut s h eq 300 5412 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^306) 0 := oneCut s h eq 306 4198 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^309) 0 := oneCut s h eq 309 4198 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^312) 0 := oneCut s h eq 312 5904 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^318) 0 := oneCut s h eq 318 5218 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^321) 0 := oneCut s h eq 321 5123 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^324) 0 := oneCut s h eq 324 4204 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^327) 0 := oneCut s h eq 327 4204 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^330) 0 := oneCut s h eq 330 4142 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^333) 0 := oneCut s h eq 333 4142 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^336) 0 := oneCut s h eq 336 80 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^339) 0 := oneCut s h eq 339 80 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^342) 0 := oneCut s h eq 342 80 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^345) 0 := oneCut s h eq 345 80 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^405) 0 := oneCut s h eq 405 4696 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^423) 0 := oneCut s h eq 423 5132 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^450) 0 := oneCut s h eq 450 5254 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^459) 0 := oneCut s h eq 459 5208 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^460) 0 := oneCut s h eq 460 5208 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^461) 0 := oneCut s h eq 461 5208 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^462) 0 := oneCut s h eq 462 5208 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^465) 0 := oneCut s h eq 465 5208 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^468) 0 := oneCut s h eq 468 4252 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^471) 0 := oneCut s h eq 471 4252 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^489) 0 := oneCut s h eq 489 4696 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^490) 0 := oneCut s h eq 490 4696 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^491) 0 := oneCut s h eq 491 4696 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^495) 0 := oneCut s h eq 495 4696 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^496) 0 := oneCut s h eq 496 4696 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^497) 0 := oneCut s h eq 497 4696 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^498) 0 := oneCut s h eq 498 4262 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^501) 0 := oneCut s h eq 501 4262 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^510) 0 := oneCut s h eq 510 5158 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^516) 0 := oneCut s h eq 516 4268 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^519) 0 := oneCut s h eq 519 4268 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^535) 0 := oneCut s h eq 535 5282 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^536) 0 := oneCut s h eq 536 5282 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^540) 0 := oneCut s h eq 540 5164 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^541) 0 := oneCut s h eq 541 5164 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^542) 0 := oneCut s h eq 542 5164 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^546) 0 := oneCut s h eq 546 4262 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^549) 0 := oneCut s h eq 549 4262 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^552) 0 := oneCut s h eq 552 5148 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^553) 0 := oneCut s h eq 553 5148 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^554) 0 := oneCut s h eq 554 5148 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^555) 0 := oneCut s h eq 555 5656 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^556) 0 := oneCut s h eq 556 5656 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^558) 0 := oneCut s h eq 558 9278 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^561) 0 := oneCut s h eq 561 5720 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^564) 0 := oneCut s h eq 564 4156 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^567) 0 := oneCut s h eq 567 4156 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^585) 0 := oneCut s h eq 585 5123 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^627) 0 := oneCut s h eq 627 80 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^628) 0 := oneCut s h eq 628 80 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^629) 0 := oneCut s h eq 629 80 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^630) 0 := oneCut s h eq 630 80 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^633) 0 := oneCut s h eq 633 80 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^636) 0 := oneCut s h eq 636 80 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^639) 0 := oneCut s h eq 639 80 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^648) 0 := oneCut s h eq 648 80 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^651) 0 := oneCut s h eq 651 80 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^675) 0 := oneCut s h eq 675 5123 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^676) 0 := oneCut s h eq 676 5123 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^677) 0 := oneCut s h eq 677 5123 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^678) 0 := oneCut s h eq 678 1026 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^681) 0 := oneCut s h eq 681 1026 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^684) 0 := oneCut s h eq 684 5158 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^687) 0 := oneCut s h eq 687 5348 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^720) 0 := oneCut s h eq 720 80 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^721) 0 := oneCut s h eq 721 80 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^722) 0 := oneCut s h eq 722 80 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^723) 0 := oneCut s h eq 723 80 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^724) 0 := oneCut s h eq 724 80 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^725) 0 := oneCut s h eq 725 80 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^726) 0 := oneCut s h eq 726 80 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^729) 0 := oneCut s h eq 729 80 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^789) 0 := oneCut s h eq 789 4696 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^790) 0 := oneCut s h eq 790 4696 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^791) 0 := oneCut s h eq 791 4696 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^807) 0 := oneCut s h eq 807 5388 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^809) 0 := oneCut s h eq 809 5388 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^810) 0 := oneCut s h eq 810 5164 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^811) 0 := oneCut s h eq 811 5164 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^812) 0 := oneCut s h eq 812 5164 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^843) 0 := oneCut s h eq 843 5208 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^844) 0 := oneCut s h eq 844 5208 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^845) 0 := oneCut s h eq 845 5208 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^846) 0 := oneCut s h eq 846 5208 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^847) 0 := oneCut s h eq 847 5208 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^848) 0 := oneCut s h eq 848 5208 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^849) 0 := oneCut s h eq 849 5208 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^850) 0 := oneCut s h eq 850 5208 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^851) 0 := oneCut s h eq 851 5208 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^853) 0 := oneCut s h eq 853 4380 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^856) 0 := oneCut s h eq 856 4380 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^859) 0 := oneCut s h eq 859 4380 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^862) 0 := oneCut s h eq 862 4380 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^873) 0 := oneCut s h eq 873 4696 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^874) 0 := oneCut s h eq 874 4696 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^875) 0 := oneCut s h eq 875 4696 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^880) 0 := oneCut s h eq 880 4696 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^883) 0 := oneCut s h eq 883 4390 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^886) 0 := oneCut s h eq 886 4390 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^894) 0 := oneCut s h eq 894 5158 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^895) 0 := oneCut s h eq 895 5158 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^896) 0 := oneCut s h eq 896 5158 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^901) 0 := oneCut s h eq 901 4396 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^904) 0 := oneCut s h eq 904 4396 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^907) 0 := oneCut s h eq 907 4142 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^910) 0 := oneCut s h eq 910 4142 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^919) 0 := oneCut s h eq 919 5410 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^922) 0 := oneCut s h eq 922 5488 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^937) 0 := oneCut s h eq 937 5148 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^940) 0 := oneCut s h eq 940 5432 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^943) 0 := oneCut s h eq 943 5176 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^946) 0 := oneCut s h eq 946 5240 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^969) 0 := oneCut s h eq 969 5123 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^970) 0 := oneCut s h eq 970 5123 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^971) 0 := oneCut s h eq 971 5123 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^979) 0 := oneCut s h eq 979 5446 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^982) 0 := oneCut s h eq 982 1088 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^987) 0 := oneCut s h eq 987 5201 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^988) 0 := oneCut s h eq 988 5201 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^989) 0 := oneCut s h eq 989 5201 (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^990) 0 := oneCut s h eq 990 5968 (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^993) 0 := oneCut s h eq 993 1088 (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^994) 0 := oneCut s h eq 994 1088 (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^995) 0 := oneCut s h eq 995 1088 (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) (2^997) 0 := oneCut s h eq 997 5148 (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^1000) 0 := oneCut s h eq 1000 5212 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^1012) 0 := oneCut s h eq 1012 80 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^1015) 0 := oneCut s h eq 1015 80 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^1018) 0 := oneCut s h eq 1018 80 (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^1033) 0 := oneCut s h eq 1033 80 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^1036) 0 := oneCut s h eq 1036 80 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^1039) 0 := oneCut s h eq 1039 80 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^1042) 0 := oneCut s h eq 1042 80 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^1063) 0 := oneCut s h eq 1063 5154 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^1066) 0 := oneCut s h eq 1066 5123 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^1081) 0 := oneCut s h eq 1081 5904 (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^1084) 0 := oneCut s h eq 1084 5968 (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^1087) 0 := oneCut s h eq 1087 5158 (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^1090) 0 := oneCut s h eq 1090 1088 (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^1233) 0 := oneCut s h eq 1233 1088 (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) (2^1281) 0 := oneCut s h eq 1281 5158 (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^1306) 0 := oneCut s h eq 1306 1088 (by decide +kernel)
include s h eq in
private theorem c215 : Cut (present s) (2^1324) 0 := oneCut s h eq 1324 5148 (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 5644 (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 5644 (by decide +kernel)
include s h eq in
private theorem c218 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5164 (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5164 (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^1580) 0 := oneCut s h eq 1580 5164 (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 528 (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 528 (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) (2^1595) 0 := oneCut s h eq 1595 528 (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) (2^1599) 0 := oneCut s h eq 1599 528 (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) (2^1600) 0 := oneCut s h eq 1600 528 (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^1601) 0 := oneCut s h eq 1601 528 (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 528 (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 528 (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^1604) 0 := oneCut s h eq 1604 528 (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) (2^1605) 0 := oneCut s h eq 1605 528 (by decide +kernel)
include s h eq in
private theorem c231 : Cut (present s) (2^1606) 0 := oneCut s h eq 1606 528 (by decide +kernel)
include s h eq in
private theorem c232 : Cut (present s) (2^1607) 0 := oneCut s h eq 1607 528 (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^1613) 0 := oneCut s h eq 1613 528 (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) (2^1616) 0 := oneCut s h eq 1616 528 (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^1619) 0 := oneCut s h eq 1619 528 (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) (2^1622) 0 := oneCut s h eq 1622 528 (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^1625) 0 := oneCut s h eq 1625 528 (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^1628) 0 := oneCut s h eq 1628 528 (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) (2^1631) 0 := oneCut s h eq 1631 528 (by decide +kernel)
include s h eq in
private theorem c240 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 1056 (by decide +kernel)
include s h eq in
private theorem c241 : Cut (present s) (2^1651) 0 := oneCut s h eq 1651 1056 (by decide +kernel)
include s h eq in
private theorem c242 : Cut (present s) (2^1652) 0 := oneCut s h eq 1652 1056 (by decide +kernel)
include s h eq in
private theorem c243 : Cut (present s) (2^1653) 0 := oneCut s h eq 1653 1056 (by decide +kernel)
include s h eq in
private theorem c244 : Cut (present s) (2^1654) 0 := oneCut s h eq 1654 1056 (by decide +kernel)
include s h eq in
private theorem c245 : Cut (present s) (2^1655) 0 := oneCut s h eq 1655 1056 (by decide +kernel)
include s h eq in
private theorem c246 : Cut (present s) (2^1670) 0 := oneCut s h eq 1670 5132 (by decide +kernel)
include s h eq in
private theorem c247 : Cut (present s) (2^1673) 0 := oneCut s h eq 1673 5164 (by decide +kernel)
include s h eq in
private theorem c248 : Cut (present s) (2^1676) 0 := oneCut s h eq 1676 4142 (by decide +kernel)
include s h eq in
private theorem c249 : Cut (present s) (2^1679) 0 := oneCut s h eq 1679 4142 (by decide +kernel)
include s h eq in
private theorem c250 : Cut (present s) (2^1685) 0 := oneCut s h eq 1685 528 (by decide +kernel)
include s h eq in
private theorem c251 : Cut (present s) (2^1688) 0 := oneCut s h eq 1688 528 (by decide +kernel)
include s h eq in
private theorem c252 : Cut (present s) (2^1691) 0 := oneCut s h eq 1691 528 (by decide +kernel)
include s h eq in
private theorem c253 : Cut (present s) (2^1694) 0 := oneCut s h eq 1694 528 (by decide +kernel)
include s h eq in
private theorem c254 : Cut (present s) (2^1697) 0 := oneCut s h eq 1697 528 (by decide +kernel)
include s h eq in
private theorem c255 : Cut (present s) (2^1700) 0 := oneCut s h eq 1700 528 (by decide +kernel)
include s h eq in
private theorem c256 : Cut (present s) (2^1703) 0 := oneCut s h eq 1703 528 (by decide +kernel)
include s h eq in
private theorem c257 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 5123 (by decide +kernel)
include s h eq in
private theorem c258 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 5123 (by decide +kernel)
include s h eq in
private theorem c259 : Cut (present s) (2^1739) 0 := oneCut s h eq 1739 5123 (by decide +kernel)
include s h eq in
private theorem c260 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 1088 (by decide +kernel)
include s h eq in
private theorem c261 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 1088 (by decide +kernel)
include s h eq in
private theorem c262 : Cut (present s) (2^1751) 0 := oneCut s h eq 1751 1088 (by decide +kernel)
include s h eq in
private theorem c263 : Cut (present s) (2^1757) 0 := oneCut s h eq 1757 4696 (by decide +kernel)
include s h eq in
private theorem c264 : Cut (present s) (2^1760) 0 := oneCut s h eq 1760 4696 (by decide +kernel)
include s h eq in
private theorem c265 : Cut (present s) (2^1763) 0 := oneCut s h eq 1763 4696 (by decide +kernel)
include s h eq in
private theorem c266 : Cut (present s) (2^1766) 0 := oneCut s h eq 1766 4696 (by decide +kernel)
include s h eq in
private theorem c267 : Cut (present s) (2^1769) 0 := oneCut s h eq 1769 4696 (by decide +kernel)
include s h eq in
private theorem c268 : Cut (present s) (2^1781) 0 := oneCut s h eq 1781 80 (by decide +kernel)
include s h eq in
private theorem c269 : Cut (present s) (2^1784) 0 := oneCut s h eq 1784 80 (by decide +kernel)
include s h eq in
private theorem c270 : Cut (present s) (2^1787) 0 := oneCut s h eq 1787 80 (by decide +kernel)
include s h eq in
private theorem c271 : Cut (present s) (2^1790) 0 := oneCut s h eq 1790 80 (by decide +kernel)
include s h eq in
private theorem c272 : Cut (present s) (2^1793) 0 := oneCut s h eq 1793 80 (by decide +kernel)
include s h eq in
private theorem c273 : Cut (present s) (2^1796) 0 := oneCut s h eq 1796 80 (by decide +kernel)
include s h eq in
private theorem c274 : Cut (present s) (2^1799) 0 := oneCut s h eq 1799 80 (by decide +kernel)
include s h eq in
private theorem c275 : Cut (present s) (2^1832) 0 := oneCut s h eq 1832 5154 (by decide +kernel)
include s h eq in
private theorem c276 : Cut (present s) (2^1835) 0 := oneCut s h eq 1835 5123 (by decide +kernel)
include s h eq in
private theorem c277 : Cut (present s) (2^1838) 0 := oneCut s h eq 1838 5412 (by decide +kernel)
include s h eq in
private theorem c278 : Cut (present s) (2^1844) 0 := oneCut s h eq 1844 4198 (by decide +kernel)
include s h eq in
private theorem c279 : Cut (present s) (2^1847) 0 := oneCut s h eq 1847 4198 (by decide +kernel)
include s h eq in
private theorem c280 : Cut (present s) (2^1989) 0 := oneCut s h eq 1989 528 (by decide +kernel)
include s h eq in
private theorem c281 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 4262 (by decide +kernel)
include s h eq in
private theorem c282 : Cut (present s) (2^2075) 0 := oneCut s h eq 2075 528 (by decide +kernel)
include s h eq in
private theorem c283 : Cut (present s) (2^2081) 0 := oneCut s h eq 2081 528 (by decide +kernel)
include s h eq in
private theorem c284 : Cut (present s) (2^2349) 0 := oneCut s h eq 2349 768 (by decide +kernel)
include s h eq in
private theorem c285 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 768 (by decide +kernel)
include s h eq in
private theorem c286 : Cut (present s) (2^2351) 0 := oneCut s h eq 2351 768 (by decide +kernel)
include s h eq in
private theorem c287 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 528 (by decide +kernel)
include s h eq in
private theorem c288 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 528 (by decide +kernel)
include s h eq in
private theorem c289 : Cut (present s) (2^2422) 0 := oneCut s h eq 2422 4390 (by decide +kernel)
include s h eq in
private theorem c290 : Cut (present s) (2^2435) 0 := oneCut s h eq 2435 768 (by decide +kernel)
include s h eq in
private theorem c291 : Cut (present s) (2^2518) 0 := oneCut s h eq 2518 768 (by decide +kernel)
include s h eq in
private theorem c292 : Cut (present s) (2^2531) 0 := oneCut s h eq 2531 4696 (by decide +kernel)
include s h eq in
private theorem c293 : Cut (present s) (2^545 ||| 2^801) 0 := pairCut s h eq 545 801 83891364 (by decide +kernel)
include s h eq in
private theorem c294 : Cut (present s) (2^801 ||| 2^1647) 0 := pairCut s h eq 1647 801 472126500 (by decide +kernel)
include s h eq in
private theorem c295 : Cut (present s) (2^801 ||| 2^1743) 0 := pairCut s h eq 1743 801 469833296 (by decide +kernel)
include s h eq in
private theorem c296 : Cut (present s) (2^801 ||| 2^1746) 0 := pairCut s h eq 1746 801 474093136 (by decide +kernel)
include s h eq in
private theorem c297 : Cut (present s) (2^801 ||| 2^815 ||| 2^1557) 0 := manyCut s h eq {801,815,1557} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c298 : Cut (present s) (2^827 ||| 2^1557) 0 := pairCut s h eq 827 1557 469964112 (by decide +kernel)
include s h eq in
private theorem c299 : Cut (present s) (2^1557 ||| 2^1558) 0 := pairCut s h eq 1558 1557 274206808 (by decide +kernel)
include s h eq in
private theorem c300 : Cut (present s) (2^801 ||| 2^1557 ||| 2^1570) 0 := manyCut s h eq {801,1557,1570} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c301 : Cut (present s) (2^801 ||| 2^1557 ||| 2^1582) 0 := manyCut s h eq {801,1557,1582} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c302 : Cut (present s) (2^1557 ||| 2^1642) 0 := pairCut s h eq 1642 1557 274206808 (by decide +kernel)
include s h eq in
private theorem c303 : Cut (present s) (2^1557 ||| 2^1648) 0 := pairCut s h eq 1648 1557 274206808 (by decide +kernel)
include s h eq in
private theorem c304 : Cut (present s) (2^801 ||| 2^1744) 0 := pairCut s h eq 1744 801 474027600 (by decide +kernel)
include s h eq in
private theorem c305 : Cut (present s) (2^442 ||| 2^1747) 0 := pairCut s h eq 442 1747 71310530 (by decide +kernel)
include s h eq in
private theorem c306 : Cut (present s) (2^448 ||| 2^1747) 0 := pairCut s h eq 448 1747 142612578 (by decide +kernel)
include s h eq in
private theorem c307 : Cut (present s) (2^508 ||| 2^1747) 0 := pairCut s h eq 508 1747 142613058 (by decide +kernel)
include s h eq in
private theorem c308 : Cut (present s) (2^532 ||| 2^1747) 0 := pairCut s h eq 532 1747 142613058 (by decide +kernel)
include s h eq in
private theorem c309 : Cut (present s) (2^538 ||| 2^1747) 0 := pairCut s h eq 538 1747 67247298 (by decide +kernel)
include s h eq in
private theorem c310 : Cut (present s) (2^544 ||| 2^1747) 0 := pairCut s h eq 544 1747 67377730 (by decide +kernel)
include s h eq in
private theorem c311 : Cut (present s) (2^544 ||| 2^801 ||| 2^1569) 0 := manyCut s h eq {544,801,1569} {2,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c312 : Cut (present s) (2^801 ||| 2^803 ||| 2^1569) 0 := manyCut s h eq {801,803,1569} {2,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c313 : Cut (present s) (2^815 ||| 2^1569) 0 := pairCut s h eq 815 1569 201332004 (by decide +kernel)
include s h eq in
private theorem c314 : Cut (present s) (2^827 ||| 2^1569) 0 := pairCut s h eq 827 1569 469964112 (by decide +kernel)
include s h eq in
private theorem c315 : Cut (present s) (2^899 ||| 2^1569) 0 := pairCut s h eq 899 1569 201332004 (by decide +kernel)
include s h eq in
private theorem c316 : Cut (present s) (2^992 ||| 2^1569) 0 := pairCut s h eq 992 1569 441980240 (by decide +kernel)
include s h eq in
private theorem c317 : Cut (present s) (2^801 ||| 2^1558 ||| 2^1569) 0 := manyCut s h eq {801,1558,1569} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c318 : Cut (present s) (2^1569 ||| 2^1570) 0 := pairCut s h eq 1570 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c319 : Cut (present s) (2^1569 ||| 2^1582) 0 := pairCut s h eq 1582 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c320 : Cut (present s) (2^508 ||| 2^801 ||| 2^893) 0 := manyCut s h eq {508,801,893} {4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c321 : Cut (present s) (2^509 ||| 2^893) 0 := pairCut s h eq 509 893 201333764 (by decide +kernel)
include s h eq in
private theorem c322 : Cut (present s) (2^801 ||| 2^893 ||| 2^1569 ||| 2^1642) 0 := manyCut s h eq {801,893,1569,1642} {2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c323 : Cut (present s) (2^1569 ||| 2^1648) 0 := pairCut s h eq 1648 1569 100668452 (by decide +kernel)
include s h eq in
private theorem c324 : Cut (present s) (2^417 ||| 2^801 ||| 2^893) 0 := manyCut s h eq {417,801,893} {4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c325 : Cut (present s) (2^442 ||| 2^1581) 0 := pairCut s h eq 442 1581 335747116 (by decide +kernel)
include s h eq in
private theorem c326 : Cut (present s) (2^538 ||| 2^1581) 0 := pairCut s h eq 538 1581 67246604 (by decide +kernel)
include s h eq in
private theorem c327 : Cut (present s) (2^801 ||| 2^803 ||| 2^1581) 0 := manyCut s h eq {801,803,1581} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c328 : Cut (present s) (2^815 ||| 2^1581) 0 := pairCut s h eq 815 1581 786444 (by decide +kernel)
include s h eq in
private theorem c329 : Cut (present s) (2^992 ||| 2^1581) 0 := pairCut s h eq 992 1581 134747472 (by decide +kernel)
include s h eq in
private theorem c330 : Cut (present s) (2^443 ||| 2^1581) 0 := pairCut s h eq 443 1581 335747116 (by decide +kernel)
include s h eq in
private theorem c331 : Cut (present s) (2^801 ||| 2^1558 ||| 2^1581) 0 := manyCut s h eq {801,1558,1581} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c332 : Cut (present s) (2^1570 ||| 2^1581) 0 := pairCut s h eq 1570 1581 34079240 (by decide +kernel)
include s h eq in
private theorem c333 : Cut (present s) (2^1581 ||| 2^1582) 0 := pairCut s h eq 1582 1581 786444 (by decide +kernel)
include s h eq in
private theorem c334 : Cut (present s) (2^801 ||| 2^802 ||| 2^1581) 0 := manyCut s h eq {801,802,1581} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c335 : Cut (present s) (2^808 ||| 2^1581) 0 := pairCut s h eq 808 1581 786444 (by decide +kernel)
include s h eq in
private theorem c336 : Cut (present s) (2^814 ||| 2^1581) 0 := pairCut s h eq 814 1581 786444 (by decide +kernel)
include s h eq in
private theorem c337 : Cut (present s) (2^1577 ||| 2^1581) 0 := pairCut s h eq 1577 1581 786444 (by decide +kernel)
include s h eq in
private theorem c338 : Cut (present s) (2^1581 ||| 2^1583) 0 := pairCut s h eq 1583 1581 786444 (by decide +kernel)
include s h eq in
private theorem c339 : Cut (present s) (2^1581 ||| 2^1661) 0 := pairCut s h eq 1661 1581 34079240 (by decide +kernel)
include s h eq in
private theorem c340 : Cut (present s) (2^1581 ||| 2^1664) 0 := pairCut s h eq 1664 1581 34079240 (by decide +kernel)
include s h eq in
private theorem c341 : Cut (present s) (2^1581 ||| 2^1667) 0 := pairCut s h eq 1667 1581 34079240 (by decide +kernel)
include s h eq in
private theorem c342 : Cut (present s) (2^417 ||| 2^801 ||| 2^1581) 0 := manyCut s h eq {417,801,1581} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c343 : Cut (present s) (2^441 ||| 2^1581) 0 := pairCut s h eq 441 1581 335747116 (by decide +kernel)
include s h eq in
private theorem c344 : Cut (present s) (2^442 ||| 2^827) 0 := pairCut s h eq 442 827 271323180 (by decide +kernel)
include s h eq in
private theorem c345 : Cut (present s) (2^448 ||| 2^827) 0 := pairCut s h eq 448 827 407966860 (by decide +kernel)
include s h eq in
private theorem c346 : Cut (present s) (2^544 ||| 2^827) 0 := pairCut s h eq 544 827 407966764 (by decide +kernel)
include s h eq in
private theorem c347 : Cut (present s) (2^443 ||| 2^827) 0 := pairCut s h eq 443 827 271323180 (by decide +kernel)
include s h eq in
private theorem c348 : Cut (present s) (2^449 ||| 2^827) 0 := pairCut s h eq 449 827 407966860 (by decide +kernel)
include s h eq in
private theorem c349 : Cut (present s) (2^827 ||| 2^1558) 0 := pairCut s h eq 1558 827 469965136 (by decide +kernel)
include s h eq in
private theorem c350 : Cut (present s) (2^827 ||| 2^1570) 0 := pairCut s h eq 1570 827 469965136 (by decide +kernel)
include s h eq in
private theorem c351 : Cut (present s) (2^827 ||| 2^1642) 0 := pairCut s h eq 1642 827 335747408 (by decide +kernel)
include s h eq in
private theorem c352 : Cut (present s) (2^808 ||| 2^827) 0 := pairCut s h eq 808 827 151000076 (by decide +kernel)
include s h eq in
private theorem c353 : Cut (present s) (2^814 ||| 2^827) 0 := pairCut s h eq 814 827 151000108 (by decide +kernel)
include s h eq in
private theorem c354 : Cut (present s) (2^826 ||| 2^827) 0 := pairCut s h eq 826 827 271323180 (by decide +kernel)
include s h eq in
private theorem c355 : Cut (present s) (2^827 ||| 2^832) 0 := pairCut s h eq 832 827 17826064 (by decide +kernel)
include s h eq in
private theorem c356 : Cut (present s) (2^827 ||| 2^835) 0 := pairCut s h eq 835 827 17826064 (by decide +kernel)
include s h eq in
private theorem c357 : Cut (present s) (2^827 ||| 2^838) 0 := pairCut s h eq 838 827 17826064 (by decide +kernel)
include s h eq in
private theorem c358 : Cut (present s) (2^827 ||| 2^916) 0 := pairCut s h eq 916 827 17826064 (by decide +kernel)
include s h eq in
private theorem c359 : Cut (present s) (2^976 ||| 2^1581) 0 := pairCut s h eq 976 1581 470096408 (by decide +kernel)
include s h eq in
private theorem c360 : Cut (present s) (2^801 ||| 2^991) 0 := pairCut s h eq 991 801 357176912 (by decide +kernel)
include s h eq in
private theorem c361 : Cut (present s) (2^1060 ||| 2^1581) 0 := pairCut s h eq 1060 1581 303829532 (by decide +kernel)
include s h eq in
private theorem c362 : Cut (present s) (2^892 ||| 2^1648) 0 := pairCut s h eq 1648 892 69213220 (by decide +kernel)
include s h eq in
private theorem c363 : Cut (present s) (2^892 ||| 2^1744) 0 := pairCut s h eq 1744 892 469833296 (by decide +kernel)
include s h eq in
private theorem c364 : Cut (present s) (2^532 ||| 2^533 ||| 2^1581) 0 := manyCut s h eq {532,533,1581} {1,2,3} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c365 : Cut (present s) (2^532 ||| 2^539) 0 := pairCut s h eq 539 532 75504706 (by decide +kernel)
include s h eq in
private theorem c366 : Cut (present s) (2^545 ||| 2^827) 0 := pairCut s h eq 545 827 83891244 (by decide +kernel)
include s h eq in
private theorem c367 : Cut (present s) (2^557 ||| 2^827) 0 := pairCut s h eq 557 827 407966860 (by decide +kernel)
include s h eq in
private theorem c368 : Cut (present s) (2^507 ||| 2^801 ||| 2^893) 0 := manyCut s h eq {507,801,893} {4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c369 : Cut (present s) (2^513 ||| 2^893) 0 := pairCut s h eq 513 893 346690694 (by decide +kernel)
include s h eq in
private theorem c370 : Cut (present s) (2^531 ||| 2^1581) 0 := pairCut s h eq 531 1581 504109580 (by decide +kernel)
include s h eq in
private theorem c371 : Cut (present s) (2^534 ||| 2^1581) 0 := pairCut s h eq 534 1581 67246604 (by decide +kernel)
include s h eq in
private theorem c372 : Cut (present s) (2^537 ||| 2^1581) 0 := pairCut s h eq 537 1581 67246604 (by decide +kernel)
include s h eq in
private theorem c373 : Cut (present s) (2^448 ||| 2^449) 0 := pairCut s h eq 449 448 8650884 (by decide +kernel)
include s h eq in
private theorem c374 : Cut (present s) (2^448 ||| 2^539) 0 := pairCut s h eq 539 448 75502690 (by decide +kernel)
include s h eq in
private theorem c375 : Cut (present s) (2^448 ||| 2^545) 0 := pairCut s h eq 545 448 8650884 (by decide +kernel)
include s h eq in
private theorem c376 : Cut (present s) (2^448 ||| 2^557) 0 := pairCut s h eq 557 448 337384604 (by decide +kernel)
include s h eq in
private theorem c377 : Cut (present s) (2^448 ||| 2^1582) 0 := pairCut s h eq 1582 448 75504780 (by decide +kernel)
include s h eq in
private theorem c378 : Cut (present s) (2^448 ||| 2^808) 0 := pairCut s h eq 808 448 67378188 (by decide +kernel)
include s h eq in
private theorem c379 : Cut (present s) (2^448 ||| 2^814) 0 := pairCut s h eq 814 448 67378316 (by decide +kernel)
include s h eq in
private theorem c380 : Cut (present s) (2^448 ||| 2^826) 0 := pairCut s h eq 826 448 340859020 (by decide +kernel)
include s h eq in
private theorem c381 : Cut (present s) (2^447 ||| 2^448) 0 := pairCut s h eq 447 448 8650884 (by decide +kernel)
include s h eq in
private theorem c382 : Cut (present s) (2^448 ||| 2^453) 0 := pairCut s h eq 453 448 8650884 (by decide +kernel)
include s h eq in
private theorem c383 : Cut (present s) (2^448 ||| 2^534) 0 := pairCut s h eq 534 448 142611490 (by decide +kernel)
include s h eq in
private theorem c384 : Cut (present s) (2^448 ||| 2^537) 0 := pairCut s h eq 537 448 142611554 (by decide +kernel)
include s h eq in
private theorem c385 : Cut (present s) (2^448 ||| 2^543) 0 := pairCut s h eq 543 448 8650884 (by decide +kernel)
include s h eq in
private theorem c386 : Cut (present s) (2^448 ||| 2^591) 0 := pairCut s h eq 591 448 8650884 (by decide +kernel)
include s h eq in
private theorem c387 : Cut (present s) (2^603 ||| 2^893) 0 := pairCut s h eq 603 893 340334884 (by decide +kernel)
include s h eq in
private theorem c388 : Cut (present s) (2^696 ||| 2^893) 0 := pairCut s h eq 696 893 472650758 (by decide +kernel)
include s h eq in
private theorem c389 : Cut (present s) (2^533 ||| 2^1582) 0 := pairCut s h eq 1582 533 75503116 (by decide +kernel)
include s h eq in
private theorem c390 : Cut (present s) (2^533 ||| 2^1577) 0 := pairCut s h eq 1577 533 470553612 (by decide +kernel)
include s h eq in
private theorem c391 : Cut (present s) (2^533 ||| 2^537) 0 := pairCut s h eq 537 533 201333826 (by decide +kernel)
include s h eq in
private theorem c392 : Cut (present s) (2^533 ||| 2^696) 0 := pairCut s h eq 696 533 75502598 (by decide +kernel)
include s h eq in
private theorem c393 : Cut (present s) (2^699 ||| 2^832) 0 := pairCut s h eq 832 699 454300948 (by decide +kernel)
include s h eq in
private theorem c394 : Cut (present s) (2^699 ||| 2^835) 0 := pairCut s h eq 835 699 342365460 (by decide +kernel)
include s h eq in
private theorem c395 : Cut (present s) (2^892 ||| 2^893) 0 := pairCut s h eq 892 893 18874656 (by decide +kernel)
include s h eq in
private theorem c396 : Cut (present s) (2^893 ||| 2^898) 0 := pairCut s h eq 898 893 18874656 (by decide +kernel)
include s h eq in
private theorem c397 : Cut (present s) (2^699 ||| 2^916) 0 := pairCut s h eq 916 699 359667472 (by decide +kernel)
include s h eq in
private theorem c398 : Cut (present s) (2^699 ||| 2^1060) 0 := pairCut s h eq 1060 699 6291552 (by decide +kernel)
include s h eq in
private theorem c399 : Cut (present s) (2^699 ||| 2^1559) 0 := pairCut s h eq 1559 699 276303992 (by decide +kernel)
include s h eq in
private theorem c400 : Cut (present s) (2^801 ||| 2^838 ||| 2^1581 ||| 2^1642) 0 := manyCut s h eq {801,838,1581,1642} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c401 : Cut (present s) (2^838 ||| 2^1664) 0 := pairCut s h eq 1664 838 338040360 (by decide +kernel)
include s h eq in
private theorem c402 : Cut (present s) (2^1559 ||| 2^1648) 0 := pairCut s h eq 1559 1648 274206808 (by decide +kernel)
include s h eq in
private theorem c403 : Cut (present s) (2^1571 ||| 2^1648) 0 := pairCut s h eq 1571 1648 167778340 (by decide +kernel)
include s h eq in
private theorem c404 : Cut (present s) (2^1643 ||| 2^1648) 0 := pairCut s h eq 1643 1648 274206808 (by decide +kernel)
include s h eq in
private theorem c405 : Cut (present s) (2^1648 ||| 2^1649) 0 := pairCut s h eq 1649 1648 2359332 (by decide +kernel)
include s h eq in
private theorem c406 : Cut (present s) (2^1581 ||| 2^1648 ||| 2^1745) 0 := manyCut s h eq {1581,1648,1745} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c407 : Cut (present s) (2^1648 ||| 2^1748) 0 := pairCut s h eq 1748 1648 167777474 (by decide +kernel)
include s h eq in
private theorem c408 : Cut (present s) (2^699 ||| 2^1829) 0 := pairCut s h eq 1829 699 6291552 (by decide +kernel)
include s h eq in
private theorem c409 : Cut (present s) (2^1648 ||| 2^1841) 0 := pairCut s h eq 1841 1648 2359332 (by decide +kernel)
include s h eq in
private theorem c410 : Cut (present s) (2^532 ||| 2^1582) 0 := pairCut s h eq 1582 532 75503116 (by decide +kernel)
include s h eq in
private theorem c411 : Cut (present s) (2^449 ||| 2^826) 0 := pairCut s h eq 826 449 340859020 (by decide +kernel)
include s h eq in
private theorem c412 : Cut (present s) (2^449 ||| 2^1577) 0 := pairCut s h eq 1577 449 337386508 (by decide +kernel)
include s h eq in
private theorem c413 : Cut (present s) (2^449 ||| 2^1583) 0 := pairCut s h eq 1583 449 75504780 (by decide +kernel)
include s h eq in
private theorem c414 : Cut (present s) (2^447 ||| 2^449) 0 := pairCut s h eq 447 449 8650884 (by decide +kernel)
include s h eq in
private theorem c415 : Cut (present s) (2^449 ||| 2^453) 0 := pairCut s h eq 453 449 8650884 (by decide +kernel)
include s h eq in
private theorem c416 : Cut (present s) (2^449 ||| 2^534) 0 := pairCut s h eq 534 449 142611490 (by decide +kernel)
include s h eq in
private theorem c417 : Cut (present s) (2^449 ||| 2^543) 0 := pairCut s h eq 543 449 8650884 (by decide +kernel)
include s h eq in
private theorem c418 : Cut (present s) (2^449 ||| 2^591) 0 := pairCut s h eq 591 449 8650884 (by decide +kernel)
include s h eq in
private theorem c419 : Cut (present s) (2^532 ||| 2^696) 0 := pairCut s h eq 696 532 75502598 (by decide +kernel)
include s h eq in
private theorem c420 : Cut (present s) (2^557 ||| 2^1558) 0 := pairCut s h eq 1558 557 276303992 (by decide +kernel)
include s h eq in
private theorem c421 : Cut (present s) (2^557 ||| 2^1642) 0 := pairCut s h eq 1642 557 69212188 (by decide +kernel)
include s h eq in
private theorem c422 : Cut (present s) (2^557 ||| 2^1648) 0 := pairCut s h eq 1648 557 69212248 (by decide +kernel)
include s h eq in
private theorem c423 : Cut (present s) (2^557 ||| 2^1744) 0 := pairCut s h eq 1744 557 340859032 (by decide +kernel)
include s h eq in
private theorem c424 : Cut (present s) (2^443 ||| 2^544) 0 := pairCut s h eq 443 544 75503660 (by decide +kernel)
include s h eq in
private theorem c425 : Cut (present s) (2^449 ||| 2^544) 0 := pairCut s h eq 449 544 8650884 (by decide +kernel)
include s h eq in
private theorem c426 : Cut (present s) (2^509 ||| 2^544) 0 := pairCut s h eq 509 544 75503788 (by decide +kernel)
include s h eq in
private theorem c427 : Cut (present s) (2^533 ||| 2^544 ||| 2^801) 0 := manyCut s h eq {533,544,801} {2,4,5} {0} 1 (by decide +kernel)
include s h eq in
private theorem c428 : Cut (present s) (2^544 ||| 2^545) 0 := pairCut s h eq 545 544 2359332 (by decide +kernel)
include s h eq in
private theorem c429 : Cut (present s) (2^544 ||| 2^557) 0 := pairCut s h eq 557 544 272371772 (by decide +kernel)
include s h eq in
private theorem c430 : Cut (present s) (2^442 ||| 2^899) 0 := pairCut s h eq 442 899 335747364 (by decide +kernel)
include s h eq in
private theorem c431 : Cut (present s) (2^443 ||| 2^899) 0 := pairCut s h eq 443 899 335747364 (by decide +kernel)
include s h eq in
private theorem c432 : Cut (present s) (2^539 ||| 2^899) 0 := pairCut s h eq 539 899 67247138 (by decide +kernel)
include s h eq in
private theorem c433 : Cut (present s) (2^545 ||| 2^899) 0 := pairCut s h eq 545 899 338435364 (by decide +kernel)
include s h eq in
private theorem c434 : Cut (present s) (2^899 ||| 2^1570) 0 := pairCut s h eq 1570 899 201333028 (by decide +kernel)
include s h eq in
private theorem c435 : Cut (present s) (2^899 ||| 2^1642) 0 := pairCut s h eq 1642 899 335746083 (by decide +kernel)
include s h eq in
private theorem c436 : Cut (present s) (2^899 ||| 2^1747) 0 := pairCut s h eq 1747 899 341972560 (by decide +kernel)
include s h eq in
private theorem c437 : Cut (present s) (2^814 ||| 2^899) 0 := pairCut s h eq 814 899 288231726 (by decide +kernel)
include s h eq in
private theorem c438 : Cut (present s) (2^417 ||| 2^899) 0 := pairCut s h eq 417 899 335747364 (by decide +kernel)
include s h eq in
private theorem c439 : Cut (present s) (2^441 ||| 2^899) 0 := pairCut s h eq 441 899 335747364 (by decide +kernel)
include s h eq in
private theorem c440 : Cut (present s) (2^538 ||| 2^1648) 0 := pairCut s h eq 538 1648 136320194 (by decide +kernel)
include s h eq in
private theorem c441 : Cut (present s) (2^544 ||| 2^1648) 0 := pairCut s h eq 544 1648 2359332 (by decide +kernel)
include s h eq in
private theorem c442 : Cut (present s) (2^802 ||| 2^1648) 0 := pairCut s h eq 802 1648 472127524 (by decide +kernel)
include s h eq in
private theorem c443 : Cut (present s) (2^808 ||| 2^1648) 0 := pairCut s h eq 808 1648 67378212 (by decide +kernel)
include s h eq in
private theorem c444 : Cut (present s) (2^814 ||| 2^1648) 0 := pairCut s h eq 814 1648 67378212 (by decide +kernel)
include s h eq in
private theorem c445 : Cut (present s) (2^835 ||| 2^899) 0 := pairCut s h eq 835 899 83892518 (by decide +kernel)
include s h eq in
private theorem c446 : Cut (present s) (2^838 ||| 2^899) 0 := pairCut s h eq 838 899 83892518 (by decide +kernel)
include s h eq in
private theorem c447 : Cut (present s) (2^898 ||| 2^1648) 0 := pairCut s h eq 898 1648 69213220 (by decide +kernel)
include s h eq in
private theorem c448 : Cut (present s) (2^899 ||| 2^916) 0 := pairCut s h eq 916 899 18874656 (by decide +kernel)
include s h eq in
private theorem c449 : Cut (present s) (2^899 ||| 2^991) 0 := pairCut s h eq 991 899 357176912 (by decide +kernel)
include s h eq in
private theorem c450 : Cut (present s) (2^899 ||| 2^1060) 0 := pairCut s h eq 1060 899 18874656 (by decide +kernel)
include s h eq in
private theorem c451 : Cut (present s) (2^899 ||| 2^1829) 0 := pairCut s h eq 1829 899 335746640 (by decide +kernel)
include s h eq in
private theorem c452 : Cut (present s) (2^538 ||| 2^1641) 0 := pairCut s h eq 538 1641 67246115 (by decide +kernel)
include s h eq in
private theorem c453 : Cut (present s) (2^544 ||| 2^1641) 0 := pairCut s h eq 544 1641 136320140 (by decide +kernel)
include s h eq in
private theorem c454 : Cut (present s) (2^815 ||| 2^1641) 0 := pairCut s h eq 815 1641 402855052 (by decide +kernel)
include s h eq in
private theorem c455 : Cut (present s) (2^827 ||| 2^1641) 0 := pairCut s h eq 827 1641 402855248 (by decide +kernel)
include s h eq in
private theorem c456 : Cut (present s) (2^899 ||| 2^1641) 0 := pairCut s h eq 899 1641 69212195 (by decide +kernel)
include s h eq in
private theorem c457 : Cut (present s) (2^992 ||| 2^1641) 0 := pairCut s h eq 992 1641 409080920 (by decide +kernel)
include s h eq in
private theorem c458 : Cut (present s) (2^1558 ||| 2^1641) 0 := pairCut s h eq 1558 1641 274206808 (by decide +kernel)
include s h eq in
private theorem c459 : Cut (present s) (2^1582 ||| 2^1641) 0 := pairCut s h eq 1582 1641 100668556 (by decide +kernel)
include s h eq in
private theorem c460 : Cut (present s) (2^1641 ||| 2^1642) 0 := pairCut s h eq 1642 1641 270274588 (by decide +kernel)
include s h eq in
private theorem c461 : Cut (present s) (2^1641 ||| 2^1648) 0 := pairCut s h eq 1648 1641 274206808 (by decide +kernel)
include s h eq in
private theorem c462 : Cut (present s) (2^1641 ||| 2^1744) 0 := pairCut s h eq 1744 1641 100669474 (by decide +kernel)
include s h eq in
private theorem c463 : Cut (present s) (2^442 ||| 2^801 ||| 2^803 ||| 2^1641) 0 := manyCut s h eq {442,801,803,1641} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c464 : Cut (present s) (2^443 ||| 2^801 ||| 2^803 ||| 2^1641) 0 := manyCut s h eq {443,801,803,1641} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c465 : Cut (present s) (2^801 ||| 2^803 ||| 2^1570) 0 := manyCut s h eq {801,803,1570} {2,4,5} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c466 : Cut (present s) (2^803 ||| 2^1744) 0 := pairCut s h eq 1744 803 474027600 (by decide +kernel)
include s h eq in
private theorem c467 : Cut (present s) (2^803 ||| 2^1649) 0 := pairCut s h eq 1649 803 472126500 (by decide +kernel)
include s h eq in
private theorem c468 : Cut (present s) (2^801 ||| 2^893 ||| 2^1570 ||| 2^1641) 0 := manyCut s h eq {801,893,1570,1641} {2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c469 : Cut (present s) (2^442 ||| 2^813) 0 := pairCut s h eq 442 813 335747116 (by decide +kernel)
include s h eq in
private theorem c470 : Cut (present s) (2^538 ||| 2^813) 0 := pairCut s h eq 538 813 67246348 (by decide +kernel)
include s h eq in
private theorem c471 : Cut (present s) (2^813 ||| 2^815) 0 := pairCut s h eq 815 813 786444 (by decide +kernel)
include s h eq in
private theorem c472 : Cut (present s) (2^813 ||| 2^827) 0 := pairCut s h eq 827 813 83892268 (by decide +kernel)
include s h eq in
private theorem c473 : Cut (present s) (2^813 ||| 2^893) 0 := pairCut s h eq 893 813 83892524 (by decide +kernel)
include s h eq in
private theorem c474 : Cut (present s) (2^813 ||| 2^899) 0 := pairCut s h eq 899 813 288231726 (by decide +kernel)
include s h eq in
private theorem c475 : Cut (present s) (2^813 ||| 2^1569) 0 := pairCut s h eq 1569 813 201333028 (by decide +kernel)
include s h eq in
private theorem c476 : Cut (present s) (2^813 ||| 2^1581) 0 := pairCut s h eq 1581 813 786444 (by decide +kernel)
include s h eq in
private theorem c477 : Cut (present s) (2^813 ||| 2^1743) 0 := pairCut s h eq 1743 813 134485584 (by decide +kernel)
include s h eq in
private theorem c478 : Cut (present s) (2^813 ||| 2^1746) 0 := pairCut s h eq 1746 813 134485584 (by decide +kernel)
include s h eq in
private theorem c479 : Cut (present s) (2^813 ||| 2^1570) 0 := pairCut s h eq 1570 813 201333028 (by decide +kernel)
include s h eq in
private theorem c480 : Cut (present s) (2^813 ||| 2^1582) 0 := pairCut s h eq 1582 813 786444 (by decide +kernel)
include s h eq in
private theorem c481 : Cut (present s) (2^813 ||| 2^1744) 0 := pairCut s h eq 1744 813 134485584 (by decide +kernel)
include s h eq in
private theorem c482 : Cut (present s) (2^442 ||| 2^825) 0 := pairCut s h eq 442 825 271323180 (by decide +kernel)
include s h eq in
private theorem c483 : Cut (present s) (2^448 ||| 2^825) 0 := pairCut s h eq 448 825 407966860 (by decide +kernel)
include s h eq in
private theorem c484 : Cut (present s) (2^544 ||| 2^825) 0 := pairCut s h eq 544 825 407966764 (by decide +kernel)
include s h eq in
private theorem c485 : Cut (present s) (2^815 ||| 2^825) 0 := pairCut s h eq 815 825 83891244 (by decide +kernel)
include s h eq in
private theorem c486 : Cut (present s) (2^825 ||| 2^827) 0 := pairCut s h eq 827 825 271323180 (by decide +kernel)
include s h eq in
private theorem c487 : Cut (present s) (2^443 ||| 2^825) 0 := pairCut s h eq 443 825 271323180 (by decide +kernel)
include s h eq in
private theorem c488 : Cut (present s) (2^449 ||| 2^825) 0 := pairCut s h eq 449 825 407966860 (by decide +kernel)
include s h eq in
private theorem c489 : Cut (present s) (2^825 ||| 2^1557) 0 := pairCut s h eq 1557 825 201333072 (by decide +kernel)
include s h eq in
private theorem c490 : Cut (present s) (2^825 ||| 2^1581) 0 := pairCut s h eq 1581 825 201331756 (by decide +kernel)
include s h eq in
private theorem c491 : Cut (present s) (2^825 ||| 2^1558) 0 := pairCut s h eq 1558 825 469965136 (by decide +kernel)
include s h eq in
private theorem c492 : Cut (present s) (2^825 ||| 2^1570) 0 := pairCut s h eq 1570 825 469965136 (by decide +kernel)
include s h eq in
private theorem c493 : Cut (present s) (2^825 ||| 2^1642) 0 := pairCut s h eq 1642 825 335747408 (by decide +kernel)
include s h eq in
private theorem c494 : Cut (present s) (2^808 ||| 2^825) 0 := pairCut s h eq 808 825 151000076 (by decide +kernel)
include s h eq in
private theorem c495 : Cut (present s) (2^814 ||| 2^825) 0 := pairCut s h eq 814 825 151000108 (by decide +kernel)
include s h eq in
private theorem c496 : Cut (present s) (2^825 ||| 2^826) 0 := pairCut s h eq 826 825 271323180 (by decide +kernel)
include s h eq in
private theorem c497 : Cut (present s) (2^825 ||| 2^832) 0 := pairCut s h eq 832 825 17826064 (by decide +kernel)
include s h eq in
private theorem c498 : Cut (present s) (2^825 ||| 2^835) 0 := pairCut s h eq 835 825 17826064 (by decide +kernel)
include s h eq in
private theorem c499 : Cut (present s) (2^825 ||| 2^838) 0 := pairCut s h eq 838 825 17826064 (by decide +kernel)
include s h eq in
private theorem c500 : Cut (present s) (2^417 ||| 2^825) 0 := pairCut s h eq 417 825 335747408 (by decide +kernel)
include s h eq in
private theorem c501 : Cut (present s) (2^441 ||| 2^825) 0 := pairCut s h eq 441 825 271323180 (by decide +kernel)
include s h eq in
private theorem c502 : Cut (present s) (2^508 ||| 2^992) 0 := pairCut s h eq 992 508 75502674 (by decide +kernel)
include s h eq in
private theorem c503 : Cut (present s) (2^508 ||| 2^509) 0 := pairCut s h eq 509 508 8913032 (by decide +kernel)
include s h eq in
private theorem c504 : Cut (present s) (2^508 ||| 2^1582) 0 := pairCut s h eq 1582 508 67640460 (by decide +kernel)
include s h eq in
private theorem c505 : Cut (present s) (2^508 ||| 2^1642) 0 := pairCut s h eq 1642 508 69212300 (by decide +kernel)
include s h eq in
private theorem c506 : Cut (present s) (2^508 ||| 2^1744) 0 := pairCut s h eq 1744 508 469833296 (by decide +kernel)
include s h eq in
private theorem c507 : Cut (present s) (2^508 ||| 2^893 ||| 2^1648) 0 := manyCut s h eq {508,893,1648} {1,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c508 : Cut (present s) (2^539 ||| 2^1648) 0 := pairCut s h eq 539 1648 136320194 (by decide +kernel)
include s h eq in
private theorem c509 : Cut (present s) (2^545 ||| 2^1648) 0 := pairCut s h eq 545 1648 2359332 (by decide +kernel)
include s h eq in
private theorem c510 : Cut (present s) (2^1647 ||| 2^1648) 0 := pairCut s h eq 1647 1648 2359332 (by decide +kernel)
include s h eq in
private theorem c511 : Cut (present s) (2^533 ||| 2^815) 0 := pairCut s h eq 815 533 75502860 (by decide +kernel)
include s h eq in
private theorem c512 : Cut (present s) (2^533 ||| 2^992) 0 := pairCut s h eq 992 533 75502914 (by decide +kernel)
include s h eq in
private theorem c513 : Cut (present s) (2^508 ||| 2^991) 0 := pairCut s h eq 991 508 75502674 (by decide +kernel)
include s h eq in
private theorem c514 : Cut (present s) (2^508 ||| 2^1060) 0 := pairCut s h eq 1060 508 341907280 (by decide +kernel)
include s h eq in
private theorem c515 : Cut (present s) (2^976 ||| 2^1743) 0 := pairCut s h eq 1743 976 71310337 (by decide +kernel)
include s h eq in
private theorem c516 : Cut (present s) (2^815 ||| 2^1746) 0 := pairCut s h eq 815 1746 67377744 (by decide +kernel)
include s h eq in
private theorem c517 : Cut (present s) (2^899 ||| 2^1746) 0 := pairCut s h eq 899 1746 338041424 (by decide +kernel)
include s h eq in
private theorem c518 : Cut (present s) (2^992 ||| 2^1746) 0 := pairCut s h eq 992 1746 4325442 (by decide +kernel)
include s h eq in
private theorem c519 : Cut (present s) (2^1577 ||| 2^1746) 0 := pairCut s h eq 1577 1746 369891426 (by decide +kernel)
include s h eq in
private theorem c520 : Cut (present s) (2^533 ||| 2^1583 ||| 2^1746) 0 := manyCut s h eq {533,1583,1746} {1,2,3} {2} 1 (by decide +kernel)
include s h eq in
private theorem c521 : Cut (present s) (2^508 ||| 2^1648 ||| 2^1661) 0 := manyCut s h eq {508,1648,1661} {1,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c522 : Cut (present s) (2^417 ||| 2^1746) 0 := pairCut s h eq 417 1746 469965392 (by decide +kernel)
include s h eq in
private theorem c523 : Cut (present s) (2^825 ||| 2^1667) 0 := pairCut s h eq 1667 825 469965136 (by decide +kernel)
include s h eq in
private theorem c524 : Cut (present s) (2^1745 ||| 2^1746) 0 := pairCut s h eq 1745 1746 37749312 (by decide +kernel)
include s h eq in
private theorem c525 : Cut (present s) (2^1746 ||| 2^1748) 0 := pairCut s h eq 1748 1746 4325442 (by decide +kernel)
include s h eq in
private theorem c526 : Cut (present s) (2^803 ||| 2^1829) 0 := pairCut s h eq 1829 803 335746640 (by decide +kernel)
include s h eq in
private theorem c527 : Cut (present s) (2^803 ||| 2^1841) 0 := pairCut s h eq 1841 803 83891300 (by decide +kernel)
include s h eq in
private theorem c528 : Cut (present s) (2^453 ||| 2^1664) 0 := pairCut s h eq 453 1664 405150248 (by decide +kernel)
include s h eq in
private theorem c529 : Cut (present s) (2^507 ||| 2^508) 0 := pairCut s h eq 507 508 8913032 (by decide +kernel)
include s h eq in
private theorem c530 : Cut (present s) (2^531 ||| 2^1746) 0 := pairCut s h eq 531 1746 507648578 (by decide +kernel)
include s h eq in
private theorem c531 : Cut (present s) (2^534 ||| 2^1664) 0 := pairCut s h eq 534 1664 67247138 (by decide +kernel)
include s h eq in
private theorem c532 : Cut (present s) (2^543 ||| 2^1746) 0 := pairCut s h eq 543 1746 67377730 (by decide +kernel)
include s h eq in
private theorem c533 : Cut (present s) (2^591 ||| 2^976) 0 := pairCut s h eq 591 976 303567384 (by decide +kernel)
include s h eq in
private theorem c534 : Cut (present s) (2^508 ||| 2^699) 0 := pairCut s h eq 699 508 8913032 (by decide +kernel)
include s h eq in
private theorem c535 : Cut (present s) (2^27 ||| 2^1648) 0 := pairCut s h eq 27 1648 469833764 (by decide +kernel)
include s h eq in
private theorem c536 : Cut (present s) (2^30 ||| 2^1664) 0 := pairCut s h eq 30 1664 273748049 (by decide +kernel)
include s h eq in
private theorem c537 : Cut (present s) (2^33 ||| 2^1746) 0 := pairCut s h eq 33 1746 469965392 (by decide +kernel)
include s h eq in
private theorem c538 : Cut (present s) (2^39 ||| 2^447) 0 := pairCut s h eq 39 447 201333772 (by decide +kernel)
include s h eq in
private theorem c539 : Cut (present s) (2^42 ||| 2^1664) 0 := pairCut s h eq 42 1664 273748049 (by decide +kernel)
include s h eq in
private theorem c540 : Cut (present s) (2^45 ||| 2^1746) 0 := pairCut s h eq 45 1746 201333328 (by decide +kernel)
include s h eq in
private theorem c541 : Cut (present s) (2^51 ||| 2^447) 0 := pairCut s h eq 51 447 336665601 (by decide +kernel)
include s h eq in
private theorem c542 : Cut (present s) (2^54 ||| 2^1664) 0 := pairCut s h eq 54 1664 471996460 (by decide +kernel)
include s h eq in
private theorem c543 : Cut (present s) (2^57 ||| 2^825) 0 := pairCut s h eq 57 825 271323180 (by decide +kernel)
include s h eq in
private theorem c544 : Cut (present s) (2^60 ||| 2^447) 0 := pairCut s h eq 60 447 201333768 (by decide +kernel)
include s h eq in
private theorem c545 : Cut (present s) (2^63 ||| 2^447) 0 := pairCut s h eq 63 447 201333761 (by decide +kernel)
include s h eq in
private theorem c546 : Cut (present s) (2^66 ||| 2^1664) 0 := pairCut s h eq 66 1664 405150248 (by decide +kernel)
include s h eq in
private theorem c547 : Cut (present s) (2^69 ||| 2^1664) 0 := pairCut s h eq 69 1664 405150248 (by decide +kernel)
include s h eq in
private theorem c548 : Cut (present s) (2^81 ||| 2^976) 0 := pairCut s h eq 81 976 407967256 (by decide +kernel)
include s h eq in
private theorem c549 : Cut (present s) (2^120 ||| 2^1664) 0 := pairCut s h eq 120 1664 273748049 (by decide +kernel)
include s h eq in
private theorem c550 : Cut (present s) (2^123 ||| 2^508) 0 := pairCut s h eq 123 508 324014928 (by decide +kernel)
include s h eq in
private theorem c551 : Cut (present s) (2^126 ||| 2^1664) 0 := pairCut s h eq 126 1664 273748049 (by decide +kernel)
include s h eq in
private theorem c552 : Cut (present s) (2^129 ||| 2^1664) 0 := pairCut s h eq 129 1664 338303018 (by decide +kernel)
include s h eq in
private theorem c553 : Cut (present s) (2^144 ||| 2^447 ||| 2^508 ||| 2^533 ||| 2^1648) 0 := manyCut s h eq {144,447,508,533,1648} {1,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c554 : Cut (present s) (2^147 ||| 2^508) 0 := pairCut s h eq 147 508 469833868 (by decide +kernel)
include s h eq in
private theorem c555 : Cut (present s) (2^150 ||| 2^1664) 0 := pairCut s h eq 150 1664 337779746 (by decide +kernel)
include s h eq in
private theorem c556 : Cut (present s) (2^153 ||| 2^508) 0 := pairCut s h eq 153 508 469964940 (by decide +kernel)
include s h eq in
private theorem c557 : Cut (present s) (2^159 ||| 2^1746) 0 := pairCut s h eq 159 1746 472128066 (by decide +kernel)
include s h eq in
private theorem c558 : Cut (present s) (2^177 ||| 2^1664) 0 := pairCut s h eq 177 1664 338303018 (by decide +kernel)
include s h eq in
private theorem c559 : Cut (present s) (2^204 ||| 2^1746) 0 := pairCut s h eq 204 1746 138417153 (by decide +kernel)
include s h eq in
private theorem c560 : Cut (present s) (2^207 ||| 2^447) 0 := pairCut s h eq 207 447 201333761 (by decide +kernel)
include s h eq in
private theorem c561 : Cut (present s) (2^210 ||| 2^1664) 0 := pairCut s h eq 210 1664 405150232 (by decide +kernel)
include s h eq in
private theorem c562 : Cut (present s) (2^216 ||| 2^1664) 0 := pairCut s h eq 216 1664 370676737 (by decide +kernel)
include s h eq in
private theorem c563 : Cut (present s) (2^219 ||| 2^1746) 0 := pairCut s h eq 219 1746 138417153 (by decide +kernel)
include s h eq in
private theorem c564 : Cut (present s) (2^222 ||| 2^1746) 0 := pairCut s h eq 222 1746 4325442 (by decide +kernel)
include s h eq in
private theorem c565 : Cut (present s) (2^228 ||| 2^1664) 0 := pairCut s h eq 228 1664 370677794 (by decide +kernel)
include s h eq in
private theorem c566 : Cut (present s) (2^231 ||| 2^1664) 0 := pairCut s h eq 231 1664 405542946 (by decide +kernel)
include s h eq in
private theorem c567 : Cut (present s) (2^234 ||| 2^1746) 0 := pairCut s h eq 234 1746 4325442 (by decide +kernel)
include s h eq in
private theorem c568 : Cut (present s) (2^303 ||| 2^1664) 0 := pairCut s h eq 303 1664 136321560 (by decide +kernel)
include s h eq in
private theorem c569 : Cut (present s) (2^315 ||| 2^508) 0 := pairCut s h eq 315 508 201332496 (by decide +kernel)
include s h eq in
private theorem c570 : Cut (present s) (2^532 ||| 2^815) 0 := pairCut s h eq 815 532 75502860 (by decide +kernel)
include s h eq in
private theorem c571 : Cut (present s) (2^532 ||| 2^992) 0 := pairCut s h eq 992 532 75502914 (by decide +kernel)
include s h eq in
private theorem c572 : Cut (present s) (2^545 ||| 2^825) 0 := pairCut s h eq 545 825 83891244 (by decide +kernel)
include s h eq in
private theorem c573 : Cut (present s) (2^557 ||| 2^825) 0 := pairCut s h eq 557 825 407966860 (by decide +kernel)
include s h eq in
private theorem c574 : Cut (present s) (2^509 ||| 2^992) 0 := pairCut s h eq 992 509 75502674 (by decide +kernel)
include s h eq in
private theorem c575 : Cut (present s) (2^509 ||| 2^1642) 0 := pairCut s h eq 1642 509 69212300 (by decide +kernel)
include s h eq in
private theorem c576 : Cut (present s) (2^509 ||| 2^1577) 0 := pairCut s h eq 1577 509 67640332 (by decide +kernel)
include s h eq in
private theorem c577 : Cut (present s) (2^509 ||| 2^1583) 0 := pairCut s h eq 1583 509 67640460 (by decide +kernel)
include s h eq in
private theorem c578 : Cut (present s) (2^803 ||| 2^1743) 0 := pairCut s h eq 1743 803 474027600 (by decide +kernel)
include s h eq in
private theorem c579 : Cut (present s) (2^825 ||| 2^916) 0 := pairCut s h eq 916 825 17826064 (by decide +kernel)
include s h eq in
private theorem c580 : Cut (present s) (2^509 ||| 2^1648 ||| 2^1661) 0 := manyCut s h eq {509,1648,1661} {1,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c581 : Cut (present s) (2^808 ||| 2^1746) 0 := pairCut s h eq 808 1746 67377250 (by decide +kernel)
include s h eq in
private theorem c582 : Cut (present s) (2^814 ||| 2^1746) 0 := pairCut s h eq 814 1746 67377744 (by decide +kernel)
include s h eq in
private theorem c583 : Cut (present s) (2^832 ||| 2^1746) 0 := pairCut s h eq 832 1746 458233954 (by decide +kernel)
include s h eq in
private theorem c584 : Cut (present s) (2^898 ||| 2^1746) 0 := pairCut s h eq 898 1746 338041424 (by decide +kernel)
include s h eq in
private theorem c585 : Cut (present s) (2^916 ||| 2^1746) 0 := pairCut s h eq 916 1746 391124272 (by decide +kernel)
include s h eq in
private theorem c586 : Cut (present s) (2^991 ||| 2^1746) 0 := pairCut s h eq 991 1746 4325442 (by decide +kernel)
include s h eq in
private theorem c587 : Cut (present s) (2^509 ||| 2^1060) 0 := pairCut s h eq 1060 509 341907280 (by decide +kernel)
include s h eq in
private theorem c588 : Cut (present s) (2^976 ||| 2^1841) 0 := pairCut s h eq 1841 976 71308644 (by decide +kernel)
include s h eq in
private theorem c589 : Cut (present s) (2^507 ||| 2^509) 0 := pairCut s h eq 507 509 8913032 (by decide +kernel)
include s h eq in
private theorem c590 : Cut (present s) (2^532 ||| 2^537) 0 := pairCut s h eq 537 532 201333826 (by decide +kernel)
include s h eq in
private theorem c591 : Cut (present s) (2^509 ||| 2^699) 0 := pairCut s h eq 699 509 8913032 (by decide +kernel)
include s h eq in
private theorem c592 : Cut (present s) (2^123 ||| 2^509) 0 := pairCut s h eq 123 509 324014928 (by decide +kernel)
include s h eq in
private theorem c593 : Cut (present s) (2^144 ||| 2^447 ||| 2^509 ||| 2^532 ||| 2^1648) 0 := manyCut s h eq {144,447,509,532,1648} {1,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c594 : Cut (present s) (2^147 ||| 2^509) 0 := pairCut s h eq 147 509 469833868 (by decide +kernel)
include s h eq in
private theorem c595 : Cut (present s) (2^153 ||| 2^509) 0 := pairCut s h eq 153 509 469964940 (by decide +kernel)
include s h eq in
private theorem c596 : Cut (present s) (2^315 ||| 2^509) 0 := pairCut s h eq 315 509 201332496 (by decide +kernel)
include s h eq in
private theorem c597 : Cut (present s) (2^509 ||| 2^802 ||| 2^899) 0 := manyCut s h eq {509,802,899} {4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c598 : Cut (present s) (2^892 ||| 2^899) 0 := pairCut s h eq 892 899 18874656 (by decide +kernel)
include s h eq in
private theorem c599 : Cut (present s) (2^898 ||| 2^899) 0 := pairCut s h eq 898 899 18874656 (by decide +kernel)
include s h eq in
private theorem c600 : Cut (present s) (2^976 ||| 2^1570) 0 := pairCut s h eq 1570 976 469833240 (by decide +kernel)
include s h eq in
private theorem c601 : Cut (present s) (2^976 ||| 2^1642) 0 := pairCut s h eq 1642 976 469832738 (by decide +kernel)
include s h eq in
private theorem c602 : Cut (present s) (2^1558 ||| 2^1647) 0 := pairCut s h eq 1558 1647 274206808 (by decide +kernel)
include s h eq in
private theorem c603 : Cut (present s) (2^1642 ||| 2^1647) 0 := pairCut s h eq 1642 1647 274206808 (by decide +kernel)
include s h eq in
private theorem c604 : Cut (present s) (2^976 ||| 2^1744) 0 := pairCut s h eq 1744 976 71310337 (by decide +kernel)
include s h eq in
private theorem c605 : Cut (present s) (2^447 ||| 2^532 ||| 2^533) 0 := manyCut s h eq {447,532,533} {4} {0} 0 (by decide +kernel)
include s h eq in
private theorem c606 : Cut (present s) (2^453 ||| 2^532 ||| 2^533) 0 := manyCut s h eq {453,532,533} {4} {0} 0 (by decide +kernel)
include s h eq in
private theorem c607 : Cut (present s) (2^507 ||| 2^532 ||| 2^533) 0 := manyCut s h eq {507,532,533} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c608 : Cut (present s) (2^513 ||| 2^825) 0 := pairCut s h eq 513 825 67249326 (by decide +kernel)
include s h eq in
private theorem c609 : Cut (present s) (2^531 ||| 2^532 ||| 2^533) 0 := manyCut s h eq {531,532,533} {1,2,3} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c610 : Cut (present s) (2^532 ||| 2^533 ||| 2^534) 0 := manyCut s h eq {532,533,534} {4,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c611 : Cut (present s) (2^543 ||| 2^825) 0 := pairCut s h eq 543 825 83891244 (by decide +kernel)
include s h eq in
private theorem c612 : Cut (present s) (2^603 ||| 2^825) 0 := pairCut s h eq 603 825 335746248 (by decide +kernel)
include s h eq in
private theorem c613 : Cut (present s) (2^532 ||| 2^533 ||| 2^699) 0 := manyCut s h eq {532,533,699} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c614 : Cut (present s) (2^591 ||| 2^899) 0 := pairCut s h eq 899 591 402855202 (by decide +kernel)
include s h eq in
private theorem c615 : Cut (present s) (2^591 ||| 2^1581) 0 := pairCut s h eq 1581 591 402855448 (by decide +kernel)
include s h eq in
private theorem c616 : Cut (present s) (2^591 ||| 2^1743) 0 := pairCut s h eq 1743 591 71310337 (by decide +kernel)
include s h eq in
private theorem c617 : Cut (present s) (2^591 ||| 2^1642) 0 := pairCut s h eq 1642 591 402854946 (by decide +kernel)
include s h eq in
private theorem c618 : Cut (present s) (2^591 ||| 2^1744) 0 := pairCut s h eq 1744 591 71310337 (by decide +kernel)
include s h eq in
private theorem c619 : Cut (present s) (2^532 ||| 2^533 ||| 2^825 ||| 2^893 ||| 2^1648) 0 := manyCut s h eq {532,533,825,893,1648} {1,2,3,6} ∅ 2 (by decide +kernel)
include s h eq in
private theorem c620 : Cut (present s) (2^591 ||| 2^835) 0 := pairCut s h eq 835 591 482613313 (by decide +kernel)
include s h eq in
private theorem c621 : Cut (present s) (2^591 ||| 2^1060) 0 := pairCut s h eq 1060 591 303567384 (by decide +kernel)
include s h eq in
private theorem c622 : Cut (present s) (2^825 ||| 2^992) 0 := pairCut s h eq 992 825 340923730 (by decide +kernel)
include s h eq in
private theorem c623 : Cut (present s) (2^443 ||| 2^538) 0 := pairCut s h eq 443 538 8519810 (by decide +kernel)
include s h eq in
private theorem c624 : Cut (present s) (2^449 ||| 2^538) 0 := pairCut s h eq 449 538 75503714 (by decide +kernel)
include s h eq in
private theorem c625 : Cut (present s) (2^533 ||| 2^538) 0 := pairCut s h eq 533 538 142613570 (by decide +kernel)
include s h eq in
private theorem c626 : Cut (present s) (2^538 ||| 2^539) 0 := pairCut s h eq 539 538 271781939 (by decide +kernel)
include s h eq in
private theorem c627 : Cut (present s) (2^538 ||| 2^1647) 0 := pairCut s h eq 1647 538 69212354 (by decide +kernel)
include s h eq in
private theorem c628 : Cut (present s) (2^538 ||| 2^1743) 0 := pairCut s h eq 1743 538 340859042 (by decide +kernel)
include s h eq in
private theorem c629 : Cut (present s) (2^538 ||| 2^1582) 0 := pairCut s h eq 1582 538 75503116 (by decide +kernel)
include s h eq in
private theorem c630 : Cut (present s) (2^538 ||| 2^1642) 0 := pairCut s h eq 1642 538 335746083 (by decide +kernel)
include s h eq in
private theorem c631 : Cut (present s) (2^538 ||| 2^1744) 0 := pairCut s h eq 1744 538 340859042 (by decide +kernel)
include s h eq in
private theorem c632 : Cut (present s) (2^815 ||| 2^891) 0 := pairCut s h eq 815 891 338433324 (by decide +kernel)
include s h eq in
private theorem c633 : Cut (present s) (2^891 ||| 2^893) 0 := pairCut s h eq 893 891 18874656 (by decide +kernel)
include s h eq in
private theorem c634 : Cut (present s) (2^891 ||| 2^899) 0 := pairCut s h eq 899 891 18874656 (by decide +kernel)
include s h eq in
private theorem c635 : Cut (present s) (2^891 ||| 2^992) 0 := pairCut s h eq 992 891 83891282 (by decide +kernel)
include s h eq in
private theorem c636 : Cut (present s) (2^891 ||| 2^1569) 0 := pairCut s h eq 1569 891 201333028 (by decide +kernel)
include s h eq in
private theorem c637 : Cut (present s) (2^417 ||| 2^891) 0 := pairCut s h eq 417 891 201333028 (by decide +kernel)
include s h eq in
private theorem c638 : Cut (present s) (2^508 ||| 2^803 ||| 2^891) 0 := manyCut s h eq {508,803,891} {4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c639 : Cut (present s) (2^509 ||| 2^803 ||| 2^891) 0 := manyCut s h eq {509,803,891} {4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c640 : Cut (present s) (2^545 ||| 2^803) 0 := pairCut s h eq 545 803 83891364 (by decide +kernel)
include s h eq in
private theorem c641 : Cut (present s) (2^891 ||| 2^1647) 0 := pairCut s h eq 1647 891 69213220 (by decide +kernel)
include s h eq in
private theorem c642 : Cut (present s) (2^802 ||| 2^803 ||| 2^891) 0 := manyCut s h eq {802,803,891} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c643 : Cut (present s) (2^507 ||| 2^891) 0 := pairCut s h eq 507 891 201333764 (by decide +kernel)
include s h eq in
private theorem c644 : Cut (present s) (2^513 ||| 2^891) 0 := pairCut s h eq 513 891 346690694 (by decide +kernel)
include s h eq in
private theorem c645 : Cut (present s) (2^803 ||| 2^1557 ||| 2^1570) 0 := manyCut s h eq {803,1557,1570} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c646 : Cut (present s) (2^803 ||| 2^1557 ||| 2^1582) 0 := manyCut s h eq {803,1557,1582} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c647 : Cut (present s) (2^539 ||| 2^1581) 0 := pairCut s h eq 539 1581 67246604 (by decide +kernel)
include s h eq in
private theorem c648 : Cut (present s) (2^803 ||| 2^1558 ||| 2^1581) 0 := manyCut s h eq {803,1558,1581} {4,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c649 : Cut (present s) (2^513 ||| 2^1581) 0 := pairCut s h eq 513 1581 67245198 (by decide +kernel)
include s h eq in
private theorem c650 : Cut (present s) (2^543 ||| 2^891) 0 := pairCut s h eq 543 891 338435364 (by decide +kernel)
include s h eq in
private theorem c651 : Cut (present s) (2^603 ||| 2^891) 0 := pairCut s h eq 603 891 340334884 (by decide +kernel)
include s h eq in
private theorem c652 : Cut (present s) (2^696 ||| 2^891) 0 := pairCut s h eq 696 891 201331718 (by decide +kernel)
include s h eq in
private theorem c653 : Cut (present s) (2^891 ||| 2^892) 0 := pairCut s h eq 892 891 18874656 (by decide +kernel)
include s h eq in
private theorem c654 : Cut (present s) (2^891 ||| 2^898) 0 := pairCut s h eq 898 891 18874656 (by decide +kernel)
include s h eq in
private theorem c655 : Cut (present s) (2^803 ||| 2^838 ||| 2^1581 ||| 2^1642) 0 := manyCut s h eq {803,838,1581,1642} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c656 : Cut (present s) (2^533 ||| 2^544 ||| 2^803) 0 := manyCut s h eq {533,544,803} {2,4,5} {0} 1 (by decide +kernel)
include s h eq in
private theorem c657 : Cut (present s) (2^803 ||| 2^891 ||| 2^1570 ||| 2^1641) 0 := manyCut s h eq {803,891,1570,1641} {2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c658 : Cut (present s) (2^544 ||| 2^1746) 0 := pairCut s h eq 544 1746 67377730 (by decide +kernel)
include s h eq in
private theorem c659 : Cut (present s) (2^513 ||| 2^1746) 0 := pairCut s h eq 513 1746 67246672 (by decide +kernel)
include s h eq in
private theorem c660 : Cut (present s) (2^442 ||| 2^443) 0 := pairCut s h eq 443 442 271323180 (by decide +kernel)
include s h eq in
private theorem c661 : Cut (present s) (2^442 ||| 2^539) 0 := pairCut s h eq 539 442 8519810 (by decide +kernel)
include s h eq in
private theorem c662 : Cut (present s) (2^557 ||| 2^1746) 0 := pairCut s h eq 557 1746 374871192 (by decide +kernel)
include s h eq in
private theorem c663 : Cut (present s) (2^442 ||| 2^826) 0 := pairCut s h eq 826 442 271323180 (by decide +kernel)
include s h eq in
private theorem c664 : Cut (present s) (2^442 ||| 2^835) 0 := pairCut s h eq 835 442 201332004 (by decide +kernel)
include s h eq in
private theorem c665 : Cut (present s) (2^441 ||| 2^442) 0 := pairCut s h eq 441 442 271323180 (by decide +kernel)
include s h eq in
private theorem c666 : Cut (present s) (2^442 ||| 2^453) 0 := pairCut s h eq 453 442 8519810 (by decide +kernel)
include s h eq in
private theorem c667 : Cut (present s) (2^442 ||| 2^534) 0 := pairCut s h eq 534 442 8519810 (by decide +kernel)
include s h eq in
private theorem c668 : Cut (present s) (2^442 ||| 2^537) 0 := pairCut s h eq 537 442 8519810 (by decide +kernel)
include s h eq in
private theorem c669 : Cut (present s) (2^442 ||| 2^591) 0 := pairCut s h eq 591 442 335752387 (by decide +kernel)
include s h eq in
private theorem c670 : Cut (present s) (2^442 ||| 2^449 ||| 2^891 ||| 2^1558 ||| 2^1746) 0 := manyCut s h eq {442,449,891,1558,1746} {3,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c671 : Cut (present s) (2^442 ||| 2^1582) 0 := pairCut s h eq 1582 442 75502636 (by decide +kernel)
include s h eq in
private theorem c672 : Cut (present s) (2^1744 ||| 2^1746) 0 := pairCut s h eq 1744 1746 37749312 (by decide +kernel)
include s h eq in
private theorem c673 : Cut (present s) (2^449 ||| 2^916) 0 := pairCut s h eq 916 449 470882444 (by decide +kernel)
include s h eq in
private theorem c674 : Cut (present s) (2^449 ||| 2^1060) 0 := pairCut s h eq 1060 449 340858208 (by decide +kernel)
include s h eq in
private theorem c675 : Cut (present s) (2^699 ||| 2^891 ||| 2^1661) 0 := manyCut s h eq {699,891,1661} {3,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c676 : Cut (present s) (2^442 ||| 2^1664) 0 := pairCut s h eq 1664 442 478286892 (by decide +kernel)
include s h eq in
private theorem c677 : Cut (present s) (2^699 ||| 2^891 ||| 2^1667) 0 := manyCut s h eq {699,891,1667} {3,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c678 : Cut (present s) (2^533 ||| 2^891 ||| 2^1558 ||| 2^1746) 0 := manyCut s h eq {533,891,1558,1746} {1,2,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c679 : Cut (present s) (2^442 ||| 2^1060) 0 := pairCut s h eq 1060 442 335746400 (by decide +kernel)
include s h eq in
private theorem c680 : Cut (present s) (2^533 ||| 2^891 ||| 2^1559 ||| 2^1746) 0 := manyCut s h eq {533,891,1559,1746} {1,2,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c681 : Cut (present s) (2^442 ||| 2^1583) 0 := pairCut s h eq 1583 442 75502636 (by decide +kernel)
include s h eq in
private theorem c682 : Cut (present s) (2^442 ||| 2^447 ||| 2^533) 0 := manyCut s h eq {442,447,533} {4} {0} 0 (by decide +kernel)
include s h eq in
private theorem c683 : Cut (present s) (2^442 ||| 2^803 ||| 2^838 ||| 2^1570) 0 := manyCut s h eq {442,803,838,1570} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c684 : Cut (present s) (2^442 ||| 2^803 ||| 2^838 ||| 2^1642) 0 := manyCut s h eq {442,803,838,1642} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c685 : Cut (present s) (2^699 ||| 2^1841) 0 := pairCut s h eq 1841 699 6291552 (by decide +kernel)
include s h eq in
private theorem c686 : Cut (present s) (2^443 ||| 2^448 ||| 2^891 ||| 2^1558 ||| 2^1746) 0 := manyCut s h eq {443,448,891,1558,1746} {3,5} {1} 1 (by decide +kernel)
include s h eq in
private theorem c687 : Cut (present s) (2^443 ||| 2^1582) 0 := pairCut s h eq 1582 443 75502636 (by decide +kernel)
include s h eq in
private theorem c688 : Cut (present s) (2^443 ||| 2^826) 0 := pairCut s h eq 826 443 271323180 (by decide +kernel)
include s h eq in
private theorem c689 : Cut (present s) (2^443 ||| 2^835) 0 := pairCut s h eq 835 443 475141412 (by decide +kernel)
include s h eq in
private theorem c690 : Cut (present s) (2^443 ||| 2^1060) 0 := pairCut s h eq 1060 443 335746400 (by decide +kernel)
include s h eq in
private theorem c691 : Cut (present s) (2^443 ||| 2^1583) 0 := pairCut s h eq 1583 443 75502636 (by decide +kernel)
include s h eq in
private theorem c692 : Cut (present s) (2^441 ||| 2^443) 0 := pairCut s h eq 441 443 271323180 (by decide +kernel)
include s h eq in
private theorem c693 : Cut (present s) (2^443 ||| 2^453) 0 := pairCut s h eq 453 443 8519810 (by decide +kernel)
include s h eq in
private theorem c694 : Cut (present s) (2^443 ||| 2^534) 0 := pairCut s h eq 534 443 8519810 (by decide +kernel)
include s h eq in
private theorem c695 : Cut (present s) (2^443 ||| 2^591) 0 := pairCut s h eq 591 443 335752387 (by decide +kernel)
include s h eq in
private theorem c696 : Cut (present s) (2^443 ||| 2^448 ||| 2^699 ||| 2^838) 0 := manyCut s h eq {443,448,699,838} {3,5,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c697 : Cut (present s) (2^448 ||| 2^916) 0 := pairCut s h eq 916 448 201332876 (by decide +kernel)
include s h eq in
private theorem c698 : Cut (present s) (2^533 ||| 2^891 ||| 2^1661 ||| 2^1746) 0 := manyCut s h eq {533,891,1661,1746} {1,2,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c699 : Cut (present s) (2^441 ||| 2^448 ||| 2^533) 0 := manyCut s h eq {441,448,533} {4} {0} 0 (by decide +kernel)
include s h eq in
private theorem c700 : Cut (present s) (2^1570 ||| 2^1571) 0 := pairCut s h eq 1570 1571 34079240 (by decide +kernel)
include s h eq in
private theorem c701 : Cut (present s) (2^1571 ||| 2^1642 ||| 2^1746) 0 := manyCut s h eq {1571,1642,1746} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c702 : Cut (present s) (2^1570 ||| 2^1643 ||| 2^1746) 0 := manyCut s h eq {1570,1643,1746} {1} {2} 0 (by decide +kernel)
include s h eq in
private theorem c703 : Cut (present s) (2^1642 ||| 2^1643) 0 := pairCut s h eq 1642 1643 270274588 (by decide +kernel)
include s h eq in
private theorem c704 : Cut (present s) (2^699 ||| 2^891 ||| 2^1664) 0 := manyCut s h eq {699,891,1664} {3,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c705 : Cut (present s) (2^532 ||| 2^533 ||| 2^891 ||| 2^1746) 0 := manyCut s h eq {532,533,891,1746} {1,2,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c706 : Cut (present s) (2^545 ||| 2^1746) 0 := pairCut s h eq 545 1746 67377730 (by decide +kernel)
include s h eq in
private theorem c707 : Cut (present s) (2^532 ||| 2^891 ||| 2^1558 ||| 2^1746) 0 := manyCut s h eq {532,891,1558,1746} {1,2,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c708 : Cut (present s) (2^532 ||| 2^891 ||| 2^1559 ||| 2^1746) 0 := manyCut s h eq {532,891,1559,1746} {1,2,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c709 : Cut (present s) (2^532 ||| 2^1583 ||| 2^1746) 0 := manyCut s h eq {532,1583,1746} {1,2,3} {2} 1 (by decide +kernel)
include s h eq in
private theorem c710 : Cut (present s) (2^443 ||| 2^447 ||| 2^532) 0 := manyCut s h eq {443,447,532} {4} {0} 0 (by decide +kernel)
include s h eq in
private theorem c711 : Cut (present s) (2^443 ||| 2^803 ||| 2^838 ||| 2^1570) 0 := manyCut s h eq {443,803,838,1570} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c712 : Cut (present s) (2^443 ||| 2^803 ||| 2^838 ||| 2^1642) 0 := manyCut s h eq {443,803,838,1642} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c713 : Cut (present s) (2^532 ||| 2^891 ||| 2^1661 ||| 2^1746) 0 := manyCut s h eq {532,891,1661,1746} {1,2,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c714 : Cut (present s) (2^441 ||| 2^449 ||| 2^532) 0 := manyCut s h eq {441,449,532} {4} {0} 0 (by decide +kernel)
include s h eq in
private theorem c715 : Cut (present s) (2^449 ||| 2^1748) 0 := pairCut s h eq 1748 449 75502690 (by decide +kernel)
include s h eq in
private theorem c716 : Cut (present s) (2^539 ||| 2^827) 0 := pairCut s h eq 539 827 67247170 (by decide +kernel)
include s h eq in
private theorem c717 : Cut (present s) (2^891 ||| 2^1743) 0 := pairCut s h eq 1743 891 469833296 (by decide +kernel)
include s h eq in
private theorem c718 : Cut (present s) (2^509 ||| 2^891 ||| 2^1746) 0 := manyCut s h eq {509,891,1746} {1,4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c719 : Cut (present s) (2^509 ||| 2^802 ||| 2^891) 0 := manyCut s h eq {509,802,891} {4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c720 : Cut (present s) (2^509 ||| 2^891 ||| 2^1648) 0 := manyCut s h eq {509,891,1648} {1,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c721 : Cut (present s) (2^509 ||| 2^991) 0 := pairCut s h eq 991 509 75502674 (by decide +kernel)
include s h eq in
private theorem c722 : Cut (present s) (2^508 ||| 2^891 ||| 2^1746) 0 := manyCut s h eq {508,891,1746} {1,4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c723 : Cut (present s) (2^508 ||| 2^891 ||| 2^1648) 0 := manyCut s h eq {508,891,1648} {1,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c724 : Cut (present s) (2^442 ||| 2^897) 0 := pairCut s h eq 442 897 335747364 (by decide +kernel)
include s h eq in
private theorem c725 : Cut (present s) (2^815 ||| 2^897) 0 := pairCut s h eq 815 897 288231726 (by decide +kernel)
include s h eq in
private theorem c726 : Cut (present s) (2^893 ||| 2^897) 0 := pairCut s h eq 893 897 18874656 (by decide +kernel)
include s h eq in
private theorem c727 : Cut (present s) (2^897 ||| 2^899) 0 := pairCut s h eq 899 897 18874656 (by decide +kernel)
include s h eq in
private theorem c728 : Cut (present s) (2^897 ||| 2^1569) 0 := pairCut s h eq 1569 897 201333028 (by decide +kernel)
include s h eq in
private theorem c729 : Cut (present s) (2^897 ||| 2^1647) 0 := pairCut s h eq 1647 897 69213220 (by decide +kernel)
include s h eq in
private theorem c730 : Cut (present s) (2^897 ||| 2^1743) 0 := pairCut s h eq 1743 897 474027600 (by decide +kernel)
include s h eq in
private theorem c731 : Cut (present s) (2^897 ||| 2^1746) 0 := pairCut s h eq 1746 897 341972560 (by decide +kernel)
include s h eq in
private theorem c732 : Cut (present s) (2^897 ||| 2^1570) 0 := pairCut s h eq 1570 897 201333028 (by decide +kernel)
include s h eq in
private theorem c733 : Cut (present s) (2^897 ||| 2^1577) 0 := pairCut s h eq 1577 897 67639586 (by decide +kernel)
include s h eq in
private theorem c734 : Cut (present s) (2^508 ||| 2^803 ||| 2^897) 0 := manyCut s h eq {508,803,897} {4,6} {2} 1 (by decide +kernel)
include s h eq in
private theorem c735 : Cut (present s) (2^448 ||| 2^992) 0 := pairCut s h eq 448 992 142612802 (by decide +kernel)
include s h eq in
private theorem c736 : Cut (present s) (2^544 ||| 2^992) 0 := pairCut s h eq 544 992 406066340 (by decide +kernel)
include s h eq in
private theorem c737 : Cut (present s) (2^443 ||| 2^992) 0 := pairCut s h eq 443 992 71310530 (by decide +kernel)
include s h eq in
private theorem c738 : Cut (present s) (2^449 ||| 2^992) 0 := pairCut s h eq 449 992 142612802 (by decide +kernel)
include s h eq in
private theorem c739 : Cut (present s) (2^539 ||| 2^992) 0 := pairCut s h eq 539 992 67247298 (by decide +kernel)
include s h eq in
private theorem c740 : Cut (present s) (2^545 ||| 2^992) 0 := pairCut s h eq 545 992 83891364 (by decide +kernel)
include s h eq in
private theorem c741 : Cut (present s) (2^557 ||| 2^992) 0 := pairCut s h eq 557 992 67639618 (by decide +kernel)
include s h eq in
private theorem c742 : Cut (present s) (2^897 ||| 2^1642) 0 := pairCut s h eq 1642 897 335746083 (by decide +kernel)
include s h eq in
private theorem c743 : Cut (present s) (2^803 ||| 2^991) 0 := pairCut s h eq 991 803 357176912 (by decide +kernel)
include s h eq in
private theorem c744 : Cut (present s) (2^802 ||| 2^827 ||| 2^897) 0 := manyCut s h eq {802,827,897} {1} {1} 0 (by decide +kernel)
include s h eq in
private theorem c745 : Cut (present s) (2^897 ||| 2^898) 0 := pairCut s h eq 898 897 18874656 (by decide +kernel)
include s h eq in
private theorem c746 : Cut (present s) (2^897 ||| 2^991) 0 := pairCut s h eq 991 897 357176912 (by decide +kernel)
include s h eq in
private theorem c747 : Cut (present s) (2^1747) (2^448) := propagate (add 535 (c104 s h eq) (add 1306 (c214 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 1324 (c215 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 442 (c305 s h eq) (add 508 (c307 s h eq) (add 532 (c308 s h eq) (add 538 (c309 s h eq) (add 544 (c310 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c748 : Cut (present s) (2^891) (2^899 ||| 2^827 ||| 2^803) := propagate (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 815 (c632 s h eq) (add 893 (c633 s h eq) (add 992 (c635 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c749 : Cut (present s) (2^801 ||| 2^815) (2^1746 ||| 2^1641 ||| 2^1581) := propagate (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1743 (c295 s h eq) (add 1647 (c294 s h eq) (add 1557 (c297 s h eq) (add 1569 (c313 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c750 : Cut (present s) (2^801 ||| 2^1557) (2^1747 ||| 2^1648 ||| 2^1582 ||| 2^1558) := propagate (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1744 (c304 s h eq) (add 1642 (c302 s h eq) (add 1570 (c300 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c751 : Cut (present s) (2^801 ||| 2^815) (2^1746 ||| 2^1581) := propagate (add 1641 (c454 s h eq) (add 0 (c749 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c752 : Cut (present s) (2^508 ||| 2^825) (2^1747 ||| 2^1648) := propagate (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1744 (c506 s h eq) (add 1642 (c505 s h eq) (add 1582 (c504 s h eq) (add 1558 (c491 s h eq) (add 1570 (c492 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c753 : Cut (present s) (2^801 ||| 2^1558) (2^1746 ||| 2^1641) := propagate (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1743 (c295 s h eq) (add 1647 (c294 s h eq) (add 1557 (c299 s h eq) (add 1569 (c317 s h eq) (add 1581 (c331 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c754 : Cut (present s) (2^813) (2^992 ||| 2^899 ||| 2^803) := propagate (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 815 (c471 s h eq) (add 827 (c472 s h eq) (add 893 (c473 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c755 : Cut (present s) (2^508 ||| 2^827) (2^1747 ||| 2^1648) := propagate (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1744 (c506 s h eq) (add 1642 (c505 s h eq) (add 1582 (c504 s h eq) (add 1558 (c349 s h eq) (add 1570 (c350 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c756 : Cut (present s) (2^801 ||| 2^1558) (2^1746) := propagate (add 1641 (c458 s h eq) (add 0 (c753 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c757 : Cut (present s) (2^801 ||| 2^893 ||| 2^1570) (2^1746 ||| 2^1557) := propagate (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1743 (c295 s h eq) (add 1647 (c294 s h eq) (add 1569 (c318 s h eq) (add 1581 (c332 s h eq) (add 1641 (c468 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c758 : Cut (present s) (2^538 ||| 2^827) (2^1746) := propagate (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1743 (c628 s h eq) (add 1647 (c627 s h eq) (add 1641 (c452 s h eq) (add 1581 (c326 s h eq) (add 1557 (c298 s h eq) (add 1569 (c314 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c759 : Cut (present s) (2^801 ||| 2^1557) (2^1747 ||| 2^1648 ||| 2^1558) := propagate (add 1582 (c750 s h eq) (add 0 (c301 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c760 : Cut (present s) (2^544 ||| 2^897) (2^899 ||| 2^803) := propagate (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 992 (c736 s h eq) (add 827 (c346 s h eq) (add 815 (c725 s h eq) (add 893 (c726 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c761 : Cut (present s) (2^544 ||| 2^801) (2^1557) := propagate (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 1746 (c296 s h eq) (add 1743 (c295 s h eq) (add 1647 (c294 s h eq) (add 545 (c293 s h eq) (add 443 (c424 s h eq) (add 449 (c425 s h eq) (add 509 (c426 s h eq) (add 557 (c429 s h eq) (add 1641 (c453 s h eq) (add 1569 (c311 s h eq) (add 533 (c427 s h eq) (add 1581 (c6 s h) (add 539 (c2 s h) (add 0 (c647 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c762 : Cut (present s) (2^532 ||| 2^801 ||| 2^1581 ||| 2^1841) (2^1747 ||| 2^899) := propagate (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 537 (c590 s h eq) (add 992 (c571 s h eq) (add 815 (c570 s h eq) (add 696 (c419 s h eq) (add 1582 (c410 s h eq) (add 539 (c365 s h eq) (add 1746 (c296 s h eq) (add 1558 (c756 s h eq) (add 1744 (c304 s h eq) (add 545 (c293 s h eq) (add 699 (c685 s h eq) (add 803 (c527 s h eq) (add 1648 (c409 s h eq) (add 443 (c330 s h eq) (add 1570 (c332 s h eq) (add 441 (c343 s h eq) (add 533 (c364 s h eq) (add 531 (c370 s h eq) (add 534 (c371 s h eq) (add 591 (c615 s h eq) (add 513 (c649 s h eq) (add 417 (c342 s h eq) (add 1642 (c7 s h) (add 827 (c351 s h eq) (add 557 (c421 s h eq) (add 509 (c575 s h eq) (add 893 (c5 s h) (add 449 (c2 s h) (add 603 (c387 s h eq) (add 507 (c368 s h eq) (add 447 (c414 s h eq) (add 453 (c415 s h eq) (add 543 (c417 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c763 : Cut (present s) (2^532 ||| 2^801 ||| 2^1641 ||| 2^1841) (2^1747 ||| 2^899) := propagate (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 992 (c571 s h eq) (add 815 (c570 s h eq) (add 1582 (c410 s h eq) (add 1746 (c296 s h eq) (add 1558 (c756 s h eq) (add 1648 (c409 s h eq) (add 1557 (c759 s h eq) (add 1744 (c304 s h eq) (add 803 (c527 s h eq) (add 827 (c455 s h eq) (add 1642 (c460 s h eq) (add 893 (c5 s h) (add 1570 (c7 s h) (add 0 (c757 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c764 : Cut (present s) (2^532 ||| 2^801 ||| 2^1841) (2^1747 ||| 2^899) := propagate (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1746 (c296 s h eq) (add 1558 (c756 s h eq) (add 1648 (c409 s h eq) (add 1557 (c759 s h eq) (add 1744 (c304 s h eq) (add 1743 (c295 s h eq) (add 1647 (c294 s h eq) (add 803 (c527 s h eq) (add 1582 (c410 s h eq) (add 815 (c570 s h eq) (add 992 (c571 s h eq) (add 1581 (c762 s h eq) (add 1641 (c763 s h eq) (add 1569 (c6 s h) (add 827 (c314 s h eq) (add 1570 (c318 s h eq) (add 893 (c5 s h) (add 1642 (c7 s h) (add 0 (c322 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c765 : Cut (present s) (2^442 ||| 2^801 ||| 2^1569 ||| 2^1841) (2^1747 ||| 2^899) := propagate (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1746 (c296 s h eq) (add 1581 (c325 s h eq) (add 815 (c751 s h eq) (add 1582 (c671 s h eq) (add 827 (c344 s h eq) (add 1558 (c756 s h eq) (add 1744 (c304 s h eq) (add 803 (c527 s h eq) (add 1648 (c409 s h eq) (add 992 (c316 s h eq) (add 1570 (c318 s h eq) (add 893 (c5 s h) (add 1642 (c7 s h) (add 0 (c322 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c766 : Cut (present s) (2^442 ||| 2^801 ||| 2^1841) (2^1747 ||| 2^899) := propagate (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1746 (c296 s h eq) (add 1558 (c756 s h eq) (add 1648 (c409 s h eq) (add 1557 (c759 s h eq) (add 1744 (c304 s h eq) (add 1743 (c295 s h eq) (add 1647 (c294 s h eq) (add 803 (c527 s h eq) (add 1581 (c325 s h eq) (add 827 (c344 s h eq) (add 1582 (c671 s h eq) (add 815 (c751 s h eq) (add 1569 (c765 s h eq) (add 1641 (c6 s h) (add 992 (c457 s h eq) (add 1642 (c460 s h eq) (add 893 (c5 s h) (add 1570 (c7 s h) (add 0 (c757 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c767 : Cut (present s) (2^508 ||| 2^801 ||| 2^1841) (2^1747 ||| 2^899) := propagate (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 1746 (c296 s h eq) (add 1558 (c756 s h eq) (add 1744 (c304 s h eq) (add 803 (c527 s h eq) (add 1648 (c409 s h eq) (add 992 (c502 s h eq) (add 1582 (c504 s h eq) (add 1642 (c505 s h eq) (add 827 (c755 s h eq) (add 893 (c320 s h eq) (add 1570 (c7 s h) (add 815 (c5 s h) (add 1581 (c332 s h eq) (add 0 (c751 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c768 : Cut (present s) (2^801 ||| 2^1841) (2^899 ||| 2^448) := propagate (add 535 (c104 s h eq) (add 1306 (c214 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 1324 (c215 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1747 (c747 s h eq) (add 1648 (c409 s h eq) (add 1647 (c294 s h eq) (add 1743 (c295 s h eq) (add 1746 (c296 s h eq) (add 1744 (c304 s h eq) (add 1558 (c756 s h eq) (add 1557 (c759 s h eq) (add 544 (c761 s h eq) (add 532 (c764 s h eq) (add 442 (c766 s h eq) (add 508 (c767 s h eq) (add 538 (c1 s h) (add 1581 (c326 s h eq) (add 1641 (c452 s h eq) (add 1582 (c629 s h eq) (add 1642 (c630 s h eq) (add 1569 (c6 s h) (add 1570 (c7 s h) (add 0 (c318 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c769 : Cut (present s) (2^538 ||| 2^1841) (2^1558 ||| 2^899 ||| 2^448) := propagate (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 801 (c768 s h eq) (add 1747 (c747 s h eq) (add 803 (c527 s h eq) (add 1648 (c409 s h eq) (add 813 (c470 s h eq) (add 1582 (c629 s h eq) (add 1642 (c630 s h eq) (add 1744 (c631 s h eq) (add 1570 (c7 s h) (add 827 (c350 s h eq) (add 825 (c492 s h eq) (add 897 (c732 s h eq) (add 891 (c748 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c770 : Cut (present s) (2^1570) (2^899 ||| 2^803 ||| 2^801) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 827 (c350 s h eq) (add 813 (c479 s h eq) (add 825 (c492 s h eq) (add 897 (c732 s h eq) (add 891 (c748 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c771 : Cut (present s) (2^1642) (2^899 ||| 2^803 ||| 2^801) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1557 (c302 s h eq) (add 827 (c351 s h eq) (add 1641 (c460 s h eq) (add 825 (c493 s h eq) (add 1647 (c603 s h eq) (add 897 (c742 s h eq) (add 891 (c748 s h eq) (add 813 (c3 s h) (add 1569 (c475 s h eq) (add 1581 (c476 s h eq) (add 1743 (c477 s h eq) (add 1746 (c478 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c772 : Cut (present s) (2^825 ||| 2^1744 ||| 2^1841) (2^899 ||| 2^827 ||| 2^544 ||| 2^538 ||| 2^448) := propagate (add 535 (c104 s h eq) (add 1306 (c214 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 1324 (c215 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 591 (c618 s h eq) (add 508 (c506 s h eq) (add 557 (c423 s h eq) (add 699 (c685 s h eq) (add 803 (c527 s h eq) (add 442 (c482 s h eq) (add 815 (c485 s h eq) (add 443 (c487 s h eq) (add 449 (c488 s h eq) (add 417 (c500 s h eq) (add 441 (c501 s h eq) (add 545 (c572 s h eq) (add 513 (c608 s h eq) (add 543 (c611 s h eq) (add 603 (c612 s h eq) (add 992 (c622 s h eq) (add 532 (c1 s h) (add 893 (c5 s h) (add 539 (c365 s h eq) (add 696 (c419 s h eq) (add 537 (c590 s h eq) (add 509 (c321 s h eq) (add 533 (c2 s h) (add 534 (c610 s h eq) (add 447 (c605 s h eq) (add 453 (c606 s h eq) (add 507 (c607 s h eq) (add 531 (c609 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c773 : Cut (present s) (2^1744 ||| 2^1841) (2^899 ||| 2^827 ||| 2^544 ||| 2^538 ||| 2^448) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 535 (c104 s h eq) (add 1306 (c214 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 1324 (c215 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 508 (c506 s h eq) (add 813 (c481 s h eq) (add 801 (c768 s h eq) (add 803 (c527 s h eq) (add 891 (c748 s h eq) (add 825 (c772 s h eq) (add 897 (c3 s h) (add 442 (c724 s h eq) (add 815 (c725 s h eq) (add 893 (c726 s h eq) (add 532 (c1 s h) (add 992 (c5 s h) (add 0 (c571 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c774 : Cut (present s) (2^827 ||| 2^897) (2^1746 ||| 2^1641 ||| 2^976 ||| 2^892) := propagate (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 901 (c175 s h eq) (add 904 (c176 s h eq) (add 1033 (c202 s h eq) (add 907 (c177 s h eq) (add 1036 (c203 s h eq) (add 910 (c178 s h eq) (add 1039 (c204 s h eq) (add 1042 (c205 s h eq) (add 790 (c146 s h eq) (add 919 (c179 s h eq) (add 1306 (c214 s h eq) (add 922 (c180 s h eq) (add 1324 (c215 s h eq) (add 1063 (c206 s h eq) (add 937 (c181 s h eq) (add 1066 (c207 s h eq) (add 811 (c151 s h eq) (add 940 (c182 s h eq) (add 2350 (c285 s h eq) (add 943 (c183 s h eq) (add 946 (c184 s h eq) (add 1081 (c208 s h eq) (add 1084 (c209 s h eq) (add 1087 (c210 s h eq) (add 1090 (c211 s h eq) (add 2374 (c287 s h eq) (add 970 (c186 s h eq) (add 844 (c154 s h eq) (add 847 (c157 s h eq) (add 850 (c160 s h eq) (add 979 (c188 s h eq) (add 2518 (c291 s h eq) (add 853 (c162 s h eq) (add 982 (c189 s h eq) (add 856 (c163 s h eq) (add 859 (c164 s h eq) (add 988 (c191 s h eq) (add 862 (c165 s h eq) (add 2422 (c289 s h eq) (add 994 (c195 s h eq) (add 997 (c197 s h eq) (add 1000 (c198 s h eq) (add 874 (c167 s h eq) (add 880 (c169 s h eq) (add 883 (c170 s h eq) (add 1012 (c199 s h eq) (add 1018 (c201 s h eq) (add 886 (c171 s h eq) (add 1015 (c200 s h eq) (add 895 (c173 s h eq) (add 916 (c358 s h eq) (add 838 (c357 s h eq) (add 835 (c356 s h eq) (add 832 (c355 s h eq) (add 826 (c354 s h eq) (add 814 (c353 s h eq) (add 808 (c352 s h eq) (add 1569 (c314 s h eq) (add 1557 (c298 s h eq) (add 1647 (c729 s h eq) (add 1743 (c730 s h eq) (add 802 (c744 s h eq) (add 898 (c745 s h eq) (add 991 (c746 s h eq) (add 1581 (c6 s h) (add 1060 (c4 s h) (add 0 (c361 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c775 : Cut (present s) (2^1744 ||| 2^1841) (2^899 ||| 2^544 ||| 2^538 ||| 2^448) := propagate (add 535 (c104 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 901 (c175 s h eq) (add 904 (c176 s h eq) (add 1033 (c202 s h eq) (add 907 (c177 s h eq) (add 1036 (c203 s h eq) (add 910 (c178 s h eq) (add 1039 (c204 s h eq) (add 1042 (c205 s h eq) (add 790 (c146 s h eq) (add 919 (c179 s h eq) (add 1306 (c214 s h eq) (add 922 (c180 s h eq) (add 1324 (c215 s h eq) (add 1063 (c206 s h eq) (add 937 (c181 s h eq) (add 1066 (c207 s h eq) (add 811 (c151 s h eq) (add 940 (c182 s h eq) (add 2350 (c285 s h eq) (add 943 (c183 s h eq) (add 946 (c184 s h eq) (add 1081 (c208 s h eq) (add 1084 (c209 s h eq) (add 1087 (c210 s h eq) (add 1090 (c211 s h eq) (add 2374 (c287 s h eq) (add 970 (c186 s h eq) (add 844 (c154 s h eq) (add 847 (c157 s h eq) (add 850 (c160 s h eq) (add 979 (c188 s h eq) (add 2518 (c291 s h eq) (add 853 (c162 s h eq) (add 982 (c189 s h eq) (add 856 (c163 s h eq) (add 859 (c164 s h eq) (add 988 (c191 s h eq) (add 862 (c165 s h eq) (add 2422 (c289 s h eq) (add 994 (c195 s h eq) (add 997 (c197 s h eq) (add 1000 (c198 s h eq) (add 874 (c167 s h eq) (add 880 (c169 s h eq) (add 883 (c170 s h eq) (add 1012 (c199 s h eq) (add 1018 (c201 s h eq) (add 886 (c171 s h eq) (add 1015 (c200 s h eq) (add 895 (c173 s h eq) (add 801 (c768 s h eq) (add 976 (c588 s h eq) (add 892 (c363 s h eq) (add 557 (c423 s h eq) (add 1641 (c462 s h eq) (add 813 (c481 s h eq) (add 508 (c506 s h eq) (add 1746 (c672 s h eq) (add 827 (c773 s h eq) (add 1557 (c298 s h eq) (add 1569 (c314 s h eq) (add 442 (c344 s h eq) (add 443 (c347 s h eq) (add 449 (c348 s h eq) (add 808 (c352 s h eq) (add 814 (c353 s h eq) (add 826 (c354 s h eq) (add 832 (c355 s h eq) (add 835 (c356 s h eq) (add 838 (c357 s h eq) (add 916 (c358 s h eq) (add 545 (c366 s h eq) (add 825 (c486 s h eq) (add 539 (c716 s h eq) (add 532 (c1 s h) (add 897 (c774 s h eq) (add 891 (c3 s h) (add 1647 (c641 s h eq) (add 898 (c654 s h eq) (add 1743 (c717 s h eq) (add 1581 (c6 s h) (add 1060 (c361 s h eq) (add 533 (c364 s h eq) (add 509 (c2 s h) (add 991 (c721 s h eq) (add 802 (c719 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c776 : Cut (present s) (2^1841) (2^1558 ||| 2^899 ||| 2^544 ||| 2^448) := propagate (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 535 (c104 s h eq) (add 1306 (c214 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 1324 (c215 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 803 (c527 s h eq) (add 801 (c768 s h eq) (add 1642 (c771 s h eq) (add 1570 (c770 s h eq) (add 1747 (c747 s h eq) (add 1648 (c409 s h eq) (add 538 (c769 s h eq) (add 1744 (c775 s h eq) (add 1582 (c7 s h) (add 532 (c410 s h eq) (add 508 (c504 s h eq) (add 442 (c671 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c777 : Cut (present s) (2^1582) (2^544 ||| 2^538 ||| 2^448) := propagate (add 535 (c104 s h eq) (add 1306 (c214 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 1324 (c215 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 532 (c410 s h eq) (add 508 (c504 s h eq) (add 442 (c671 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c778 : Cut (present s) (2^442) (2^891 ||| 2^825 ||| 2^801) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 813 (c469 s h eq) (add 897 (c724 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c779 : Cut (present s) (2^1558) (2^992 ||| 2^899 ||| 2^803 ||| 2^801) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 827 (c349 s h eq) (add 891 (c748 s h eq) (add 825 (c491 s h eq) (add 813 (c754 s h eq) (add 897 (c3 s h) (add 815 (c725 s h eq) (add 893 (c726 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c780 : Cut (present s) (2^1558) (2^899 ||| 2^803 ||| 2^801) := propagate (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 557 (c420 s h eq) (add 992 (c779 s h eq) (add 533 (c512 s h eq) (add 509 (c574 s h eq) (add 443 (c737 s h eq) (add 449 (c738 s h eq) (add 539 (c739 s h eq) (add 545 (c740 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c781 : Cut (present s) (2^1841) (2^899 ||| 2^448) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 803 (c527 s h eq) (add 801 (c768 s h eq) (add 1558 (c780 s h eq) (add 544 (c776 s h eq) (add 827 (c346 s h eq) (add 825 (c484 s h eq) (add 992 (c736 s h eq) (add 897 (c760 s h eq) (add 891 (c748 s h eq) (add 813 (c754 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c782 : Cut (present s) (2^533 ||| 2^801 ||| 2^1841) (2^899) := propagate (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 448 (c781 s h eq) (add 1747 (c306 s h eq) (add 1746 (c296 s h eq) (add 1558 (c756 s h eq) (add 1648 (c409 s h eq) (add 1557 (c759 s h eq) (add 1744 (c304 s h eq) (add 1743 (c295 s h eq) (add 1647 (c294 s h eq) (add 992 (c735 s h eq) (add 591 (c386 s h eq) (add 543 (c385 s h eq) (add 537 (c384 s h eq) (add 534 (c383 s h eq) (add 453 (c382 s h eq) (add 447 (c381 s h eq) (add 1582 (c377 s h eq) (add 827 (c345 s h eq) (add 699 (c685 s h eq) (add 803 (c527 s h eq) (add 696 (c392 s h eq) (add 815 (c511 s h eq) (add 441 (c699 s h eq) (add 893 (c5 s h) (add 513 (c369 s h eq) (add 603 (c387 s h eq) (add 417 (c324 s h eq) (add 507 (c368 s h eq) (add 1570 (c757 s h eq) (add 531 (c0 s h) (add 1642 (c7 s h) (add 1581 (c370 s h eq) (add 1641 (c460 s h eq) (add 1569 (c322 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c783 : Cut (present s) (2^448 ||| 2^801 ||| 2^893) (2^1648 ||| 2^533) := propagate (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1747 (c306 s h eq) (add 1746 (c296 s h eq) (add 1558 (c756 s h eq) (add 1557 (c759 s h eq) (add 1744 (c304 s h eq) (add 1743 (c295 s h eq) (add 1647 (c294 s h eq) (add 1582 (c377 s h eq) (add 557 (c376 s h eq) (add 545 (c375 s h eq) (add 539 (c374 s h eq) (add 449 (c373 s h eq) (add 509 (c321 s h eq) (add 1570 (c757 s h eq) (add 443 (c2 s h) (add 1642 (c7 s h) (add 1581 (c330 s h eq) (add 1641 (c460 s h eq) (add 1569 (c322 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c784 : Cut (present s) (2^801 ||| 2^1841) (2^899) := propagate (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 448 (c781 s h eq) (add 992 (c735 s h eq) (add 827 (c345 s h eq) (add 803 (c527 s h eq) (add 1648 (c409 s h eq) (add 1746 (c296 s h eq) (add 533 (c782 s h eq) (add 893 (c783 s h eq) (add 815 (c5 s h) (add 1581 (c328 s h eq) (add 0 (c751 s h eq) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c785 : Cut (present s) (2^1841) (2^899) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 803 (c527 s h eq) (add 448 (c781 s h eq) (add 827 (c345 s h eq) (add 825 (c483 s h eq) (add 992 (c735 s h eq) (add 891 (c748 s h eq) (add 813 (c754 s h eq) (add 801 (c784 s h eq) (add 897 (c3 s h) (add 815 (c725 s h eq) (add 893 (c726 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c786 : Cut (present s) (2^448 ||| 2^1841) 0 := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 899 (c785 s h eq) (add 897 (c727 s h eq) (add 891 (c634 s h eq) (add 1746 (c517 s h eq) (add 813 (c474 s h eq) (add 1747 (c436 s h eq) (add 1642 (c435 s h eq) (add 1570 (c434 s h eq) (add 1648 (c409 s h eq) (add 1582 (c377 s h eq) (add 825 (c483 s h eq) (add 801 (c3 s h) (add 1744 (c304 s h eq) (add 1558 (c756 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c787 : Cut (present s) (2^801 ||| 2^1841) 0 := propagate (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 899 (c785 s h eq) (add 1746 (c517 s h eq) (add 1641 (c456 s h eq) (add 1747 (c436 s h eq) (add 1642 (c435 s h eq) (add 1570 (c434 s h eq) (add 1569 (c315 s h eq) (add 1648 (c409 s h eq) (add 1647 (c294 s h eq) (add 1743 (c295 s h eq) (add 1744 (c304 s h eq) (add 1558 (c756 s h eq) (add 1557 (c759 s h eq) (add 1581 (c6 s h) (add 1582 (c7 s h) (add 0 (c333 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c788 : Cut (present s) (2^1841) 0 := propagate (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 901 (c175 s h eq) (add 904 (c176 s h eq) (add 1033 (c202 s h eq) (add 907 (c177 s h eq) (add 1036 (c203 s h eq) (add 910 (c178 s h eq) (add 1039 (c204 s h eq) (add 1042 (c205 s h eq) (add 790 (c146 s h eq) (add 919 (c179 s h eq) (add 922 (c180 s h eq) (add 1063 (c206 s h eq) (add 937 (c181 s h eq) (add 1066 (c207 s h eq) (add 811 (c151 s h eq) (add 940 (c182 s h eq) (add 2350 (c285 s h eq) (add 943 (c183 s h eq) (add 946 (c184 s h eq) (add 1081 (c208 s h eq) (add 1084 (c209 s h eq) (add 1087 (c210 s h eq) (add 1090 (c211 s h eq) (add 2374 (c287 s h eq) (add 970 (c186 s h eq) (add 844 (c154 s h eq) (add 847 (c157 s h eq) (add 850 (c160 s h eq) (add 979 (c188 s h eq) (add 2518 (c291 s h eq) (add 853 (c162 s h eq) (add 982 (c189 s h eq) (add 856 (c163 s h eq) (add 859 (c164 s h eq) (add 988 (c191 s h eq) (add 862 (c165 s h eq) (add 2422 (c289 s h eq) (add 994 (c195 s h eq) (add 997 (c197 s h eq) (add 1000 (c198 s h eq) (add 874 (c167 s h eq) (add 880 (c169 s h eq) (add 883 (c170 s h eq) (add 1012 (c199 s h eq) (add 1018 (c201 s h eq) (add 886 (c171 s h eq) (add 1015 (c200 s h eq) (add 895 (c173 s h eq) (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 535 (c104 s h eq) (add 1306 (c214 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 1324 (c215 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 1648 (c409 s h eq) (add 976 (c588 s h eq) (add 699 (c685 s h eq) (add 899 (c785 s h eq) (add 442 (c430 s h eq) (add 443 (c431 s h eq) (add 539 (c432 s h eq) (add 545 (c433 s h eq) (add 1747 (c436 s h eq) (add 814 (c437 s h eq) (add 417 (c438 s h eq) (add 441 (c439 s h eq) (add 835 (c445 s h eq) (add 838 (c446 s h eq) (add 916 (c448 s h eq) (add 991 (c449 s h eq) (add 1060 (c450 s h eq) (add 813 (c474 s h eq) (add 892 (c598 s h eq) (add 898 (c599 s h eq) (add 591 (c614 s h eq) (add 891 (c634 s h eq) (add 897 (c727 s h eq) (add 448 (c786 s h eq) (add 801 (c787 s h eq) (add 825 (c3 s h) (add 544 (c484 s h eq) (add 449 (c488 s h eq) (add 808 (c494 s h eq) (add 826 (c496 s h eq) (add 832 (c497 s h eq) (add 557 (c573 s h eq) (add 513 (c608 s h eq) (add 543 (c611 s h eq) (add 603 (c612 s h eq) (add 508 (c752 s h eq) (add 802 (c4 s h) (add 509 (c597 s h eq) (add 533 (c2 s h) (add 537 (c391 s h eq) (add 696 (c392 s h eq) (add 538 (c625 s h eq) (add 532 (c1 s h) (add 534 (c610 s h eq) (add 447 (c605 s h eq) (add 453 (c606 s h eq) (add 507 (c607 s h eq) (add 531 (c609 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c789 : Cut (present s) (2^1557 ||| 2^1744) (2^891 ||| 2^801 ||| 2^448) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 535 (c104 s h eq) (add 1306 (c214 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 1324 (c215 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 825 (c489 s h eq) (add 827 (c298 s h eq) (add 538 (c631 s h eq) (add 508 (c506 s h eq) (add 813 (c481 s h eq) (add 803 (c466 s h eq) (add 442 (c778 s h eq) (add 897 (c3 s h) (add 815 (c725 s h eq) (add 893 (c726 s h eq) (add 899 (c727 s h eq) (add 544 (c760 s h eq) (add 992 (c5 s h) (add 532 (c1 s h) (add 0 (c571 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c790 : Cut (present s) (2^891) (2^827 ||| 2^803) := propagate (add 899 (c634 s h eq) (add 0 (c748 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c791 : Cut (present s) (2^1557 ||| 2^1744) (2^801) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 813 (c481 s h eq) (add 803 (c466 s h eq) (add 827 (c298 s h eq) (add 825 (c489 s h eq) (add 891 (c790 s h eq) (add 897 (c3 s h) (add 448 (c789 s h eq) (add 815 (c725 s h eq) (add 893 (c726 s h eq) (add 899 (c727 s h eq) (add 992 (c735 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c792 : Cut (present s) (2^532 ||| 2^533) (2^603 ||| 2^591 ||| 2^543 ||| 2^513 ||| 2^441 ||| 2^417) := propagate (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 537 (c590 s h eq) (add 696 (c419 s h eq) (add 699 (c613 s h eq) (add 534 (c610 s h eq) (add 447 (c605 s h eq) (add 453 (c606 s h eq) (add 507 (c607 s h eq) (add 531 (c609 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c793 : Cut (present s) (2^825 ||| 2^1744) 0 := propagate (add 535 (c104 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 901 (c175 s h eq) (add 904 (c176 s h eq) (add 1033 (c202 s h eq) (add 907 (c177 s h eq) (add 1036 (c203 s h eq) (add 910 (c178 s h eq) (add 1039 (c204 s h eq) (add 1042 (c205 s h eq) (add 790 (c146 s h eq) (add 919 (c179 s h eq) (add 1306 (c214 s h eq) (add 922 (c180 s h eq) (add 1324 (c215 s h eq) (add 1063 (c206 s h eq) (add 937 (c181 s h eq) (add 1066 (c207 s h eq) (add 811 (c151 s h eq) (add 940 (c182 s h eq) (add 2350 (c285 s h eq) (add 943 (c183 s h eq) (add 946 (c184 s h eq) (add 1081 (c208 s h eq) (add 1084 (c209 s h eq) (add 1087 (c210 s h eq) (add 1090 (c211 s h eq) (add 2374 (c287 s h eq) (add 970 (c186 s h eq) (add 844 (c154 s h eq) (add 847 (c157 s h eq) (add 850 (c160 s h eq) (add 979 (c188 s h eq) (add 2518 (c291 s h eq) (add 853 (c162 s h eq) (add 982 (c189 s h eq) (add 856 (c163 s h eq) (add 859 (c164 s h eq) (add 988 (c191 s h eq) (add 862 (c165 s h eq) (add 2422 (c289 s h eq) (add 994 (c195 s h eq) (add 997 (c197 s h eq) (add 1000 (c198 s h eq) (add 874 (c167 s h eq) (add 880 (c169 s h eq) (add 883 (c170 s h eq) (add 1012 (c199 s h eq) (add 1018 (c201 s h eq) (add 886 (c171 s h eq) (add 1015 (c200 s h eq) (add 895 (c173 s h eq) (add 538 (c631 s h eq) (add 591 (c618 s h eq) (add 976 (c604 s h eq) (add 508 (c506 s h eq) (add 803 (c466 s h eq) (add 557 (c423 s h eq) (add 892 (c363 s h eq) (add 442 (c482 s h eq) (add 448 (c483 s h eq) (add 544 (c484 s h eq) (add 815 (c485 s h eq) (add 827 (c486 s h eq) (add 443 (c487 s h eq) (add 449 (c488 s h eq) (add 808 (c494 s h eq) (add 814 (c495 s h eq) (add 826 (c496 s h eq) (add 832 (c497 s h eq) (add 835 (c498 s h eq) (add 838 (c499 s h eq) (add 417 (c500 s h eq) (add 441 (c501 s h eq) (add 545 (c572 s h eq) (add 916 (c579 s h eq) (add 513 (c608 s h eq) (add 543 (c611 s h eq) (add 603 (c612 s h eq) (add 992 (c622 s h eq) (add 532 (c1 s h) (add 539 (c365 s h eq) (add 533 (c792 s h eq) (add 509 (c2 s h) (add 893 (c321 s h eq) (add 1060 (c587 s h eq) (add 991 (c721 s h eq) (add 899 (c5 s h) (add 898 (c599 s h eq) (add 802 (c597 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c794 : Cut (present s) (2^891) (2^1746 ||| 2^1641 ||| 2^1581 ||| 2^1569 ||| 2^1557) := propagate (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1647 (c641 s h eq) (add 1743 (c717 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c795 : Cut (present s) (2^1744) (2^1746 ||| 2^1581 ||| 2^1569 ||| 2^801) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 825 (c793 s h eq) (add 1557 (c791 s h eq) (add 813 (c481 s h eq) (add 1641 (c462 s h eq) (add 891 (c794 s h eq) (add 897 (c3 s h) (add 1647 (c729 s h eq) (add 1743 (c730 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c796 : Cut (present s) (2^1569 ||| 2^1744) (2^801) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 825 (c793 s h eq) (add 813 (c481 s h eq) (add 891 (c636 s h eq) (add 897 (c728 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c797 : Cut (present s) (2^897) (2^1746 ||| 2^1641 ||| 2^992 ||| 2^976 ||| 2^892 ||| 2^815 ||| 2^803) := propagate (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 893 (c726 s h eq) (add 899 (c727 s h eq) (add 827 (c774 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c798 : Cut (present s) (2^1744) (2^1746 ||| 2^801) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 535 (c104 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 901 (c175 s h eq) (add 904 (c176 s h eq) (add 1033 (c202 s h eq) (add 907 (c177 s h eq) (add 1036 (c203 s h eq) (add 910 (c178 s h eq) (add 1039 (c204 s h eq) (add 1042 (c205 s h eq) (add 790 (c146 s h eq) (add 919 (c179 s h eq) (add 1306 (c214 s h eq) (add 922 (c180 s h eq) (add 1324 (c215 s h eq) (add 1063 (c206 s h eq) (add 937 (c181 s h eq) (add 1066 (c207 s h eq) (add 811 (c151 s h eq) (add 940 (c182 s h eq) (add 2350 (c285 s h eq) (add 943 (c183 s h eq) (add 946 (c184 s h eq) (add 1081 (c208 s h eq) (add 1084 (c209 s h eq) (add 1087 (c210 s h eq) (add 1090 (c211 s h eq) (add 2374 (c287 s h eq) (add 970 (c186 s h eq) (add 844 (c154 s h eq) (add 847 (c157 s h eq) (add 850 (c160 s h eq) (add 979 (c188 s h eq) (add 2518 (c291 s h eq) (add 853 (c162 s h eq) (add 982 (c189 s h eq) (add 856 (c163 s h eq) (add 859 (c164 s h eq) (add 988 (c191 s h eq) (add 862 (c165 s h eq) (add 2422 (c289 s h eq) (add 994 (c195 s h eq) (add 997 (c197 s h eq) (add 1000 (c198 s h eq) (add 874 (c167 s h eq) (add 880 (c169 s h eq) (add 883 (c170 s h eq) (add 1012 (c199 s h eq) (add 1018 (c201 s h eq) (add 886 (c171 s h eq) (add 1015 (c200 s h eq) (add 895 (c173 s h eq) (add 892 (c363 s h eq) (add 557 (c423 s h eq) (add 1641 (c462 s h eq) (add 803 (c466 s h eq) (add 813 (c481 s h eq) (add 508 (c506 s h eq) (add 976 (c604 s h eq) (add 538 (c631 s h eq) (add 825 (c793 s h eq) (add 1569 (c796 s h eq) (add 1581 (c795 s h eq) (add 442 (c325 s h eq) (add 815 (c328 s h eq) (add 992 (c329 s h eq) (add 443 (c330 s h eq) (add 808 (c335 s h eq) (add 814 (c336 s h eq) (add 1060 (c361 s h eq) (add 539 (c647 s h eq) (add 897 (c797 s h eq) (add 891 (c3 s h) (add 898 (c654 s h eq) (add 827 (c790 s h eq) (add 448 (c345 s h eq) (add 544 (c346 s h eq) (add 449 (c348 s h eq) (add 826 (c354 s h eq) (add 832 (c355 s h eq) (add 835 (c356 s h eq) (add 838 (c357 s h eq) (add 916 (c358 s h eq) (add 545 (c366 s h eq) (add 532 (c1 s h) (add 533 (c364 s h eq) (add 509 (c2 s h) (add 991 (c721 s h eq) (add 802 (c719 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c799 : Cut (present s) (2^891) (2^1744 ||| 2^1648 ||| 2^1582 ||| 2^1570 ||| 2^1558 ||| 2^803 ||| 2^801) := propagate (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 899 (c634 s h eq) (add 827 (c790 s h eq) (add 1642 (c771 s h eq) (add 448 (c345 s h eq) (add 1747 (c7 s h) (add 0 (c747 s h eq) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c800 : Cut (present s) (2^827) (2^1744 ||| 2^1648 ||| 2^1582 ||| 2^1570 ||| 2^1558) := propagate (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 448 (c345 s h eq) (add 1642 (c351 s h eq) (add 1747 (c747 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c801 : Cut (present s) (2^449 ||| 2^891) (2^1060 ||| 2^991 ||| 2^976 ||| 2^838 ||| 2^814 ||| 2^808 ||| 2^802 ||| 2^591 ||| 2^537 ||| 2^534 ||| 2^531 ||| 2^441) := propagate (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 901 (c175 s h eq) (add 904 (c176 s h eq) (add 1033 (c202 s h eq) (add 907 (c177 s h eq) (add 1036 (c203 s h eq) (add 910 (c178 s h eq) (add 1039 (c204 s h eq) (add 1042 (c205 s h eq) (add 790 (c146 s h eq) (add 919 (c179 s h eq) (add 1306 (c214 s h eq) (add 922 (c180 s h eq) (add 1324 (c215 s h eq) (add 1063 (c206 s h eq) (add 937 (c181 s h eq) (add 1066 (c207 s h eq) (add 811 (c151 s h eq) (add 940 (c182 s h eq) (add 2350 (c285 s h eq) (add 943 (c183 s h eq) (add 946 (c184 s h eq) (add 1081 (c208 s h eq) (add 1084 (c209 s h eq) (add 1087 (c210 s h eq) (add 1090 (c211 s h eq) (add 2374 (c287 s h eq) (add 970 (c186 s h eq) (add 844 (c154 s h eq) (add 847 (c157 s h eq) (add 850 (c160 s h eq) (add 979 (c188 s h eq) (add 2518 (c291 s h eq) (add 853 (c162 s h eq) (add 982 (c189 s h eq) (add 856 (c163 s h eq) (add 859 (c164 s h eq) (add 988 (c191 s h eq) (add 862 (c165 s h eq) (add 2422 (c289 s h eq) (add 994 (c195 s h eq) (add 997 (c197 s h eq) (add 1000 (c198 s h eq) (add 874 (c167 s h eq) (add 880 (c169 s h eq) (add 883 (c170 s h eq) (add 1012 (c199 s h eq) (add 1018 (c201 s h eq) (add 886 (c171 s h eq) (add 1015 (c200 s h eq) (add 895 (c173 s h eq) (add 898 (c654 s h eq) (add 892 (c653 s h eq) (add 696 (c652 s h eq) (add 603 (c651 s h eq) (add 543 (c650 s h eq) (add 513 (c644 s h eq) (add 507 (c643 s h eq) (add 417 (c637 s h eq) (add 826 (c411 s h eq) (add 447 (c414 s h eq) (add 453 (c415 s h eq) (add 916 (c673 s h eq) (add 699 (c0 s h) (add 832 (c393 s h eq) (add 835 (c394 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c802 : Cut (present s) (2^803 ||| 2^891 ||| 2^1581) (2^1744 ||| 2^1648 ||| 2^1582 ||| 2^1558 ||| 2^448) := propagate (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 535 (c104 s h eq) (add 1306 (c214 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 1324 (c215 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 802 (c642 s h eq) (add 991 (c743 s h eq) (add 545 (c640 s h eq) (add 509 (c639 s h eq) (add 508 (c638 s h eq) (add 539 (c647 s h eq) (add 591 (c615 s h eq) (add 537 (c372 s h eq) (add 534 (c371 s h eq) (add 531 (c370 s h eq) (add 1060 (c361 s h eq) (add 976 (c359 s h eq) (add 441 (c343 s h eq) (add 814 (c336 s h eq) (add 808 (c335 s h eq) (add 1570 (c332 s h eq) (add 443 (c330 s h eq) (add 538 (c326 s h eq) (add 442 (c325 s h eq) (add 1747 (c747 s h eq) (add 1642 (c7 s h) (add 557 (c421 s h eq) (add 838 (c655 s h eq) (add 449 (c801 s h eq) (add 533 (c2 s h) (add 532 (c364 s h eq) (add 544 (c656 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c803 : Cut (present s) (2^891 ||| 2^1581) (2^1744 ||| 2^1648 ||| 2^1582 ||| 2^1558 ||| 2^801) := propagate (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 1738 (c258 s h eq) (add 1750 (c261 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 901 (c175 s h eq) (add 904 (c176 s h eq) (add 1033 (c202 s h eq) (add 907 (c177 s h eq) (add 1036 (c203 s h eq) (add 910 (c178 s h eq) (add 1039 (c204 s h eq) (add 1042 (c205 s h eq) (add 790 (c146 s h eq) (add 919 (c179 s h eq) (add 1306 (c214 s h eq) (add 922 (c180 s h eq) (add 1324 (c215 s h eq) (add 1063 (c206 s h eq) (add 937 (c181 s h eq) (add 1066 (c207 s h eq) (add 811 (c151 s h eq) (add 940 (c182 s h eq) (add 2350 (c285 s h eq) (add 943 (c183 s h eq) (add 946 (c184 s h eq) (add 1081 (c208 s h eq) (add 1084 (c209 s h eq) (add 1087 (c210 s h eq) (add 1090 (c211 s h eq) (add 2374 (c287 s h eq) (add 970 (c186 s h eq) (add 844 (c154 s h eq) (add 847 (c157 s h eq) (add 850 (c160 s h eq) (add 979 (c188 s h eq) (add 2518 (c291 s h eq) (add 853 (c162 s h eq) (add 982 (c189 s h eq) (add 856 (c163 s h eq) (add 859 (c164 s h eq) (add 988 (c191 s h eq) (add 862 (c165 s h eq) (add 2422 (c289 s h eq) (add 994 (c195 s h eq) (add 997 (c197 s h eq) (add 1000 (c198 s h eq) (add 874 (c167 s h eq) (add 880 (c169 s h eq) (add 883 (c170 s h eq) (add 1012 (c199 s h eq) (add 1018 (c201 s h eq) (add 886 (c171 s h eq) (add 1015 (c200 s h eq) (add 895 (c173 s h eq) (add 898 (c654 s h eq) (add 892 (c653 s h eq) (add 696 (c652 s h eq) (add 603 (c651 s h eq) (add 543 (c650 s h eq) (add 513 (c644 s h eq) (add 507 (c643 s h eq) (add 417 (c637 s h eq) (add 1570 (c332 s h eq) (add 808 (c335 s h eq) (add 814 (c336 s h eq) (add 441 (c343 s h eq) (add 976 (c359 s h eq) (add 1060 (c361 s h eq) (add 531 (c370 s h eq) (add 534 (c371 s h eq) (add 537 (c372 s h eq) (add 591 (c615 s h eq) (add 803 (c799 s h eq) (add 991 (c743 s h eq) (add 802 (c642 s h eq) (add 448 (c802 s h eq) (add 1747 (c306 s h eq) (add 826 (c380 s h eq) (add 447 (c381 s h eq) (add 453 (c382 s h eq) (add 916 (c697 s h eq) (add 1642 (c7 s h) (add 699 (c0 s h) (add 838 (c655 s h eq) (add 832 (c393 s h eq) (add 835 (c394 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c804 : Cut (present s) (2^891 ||| 2^1642) (2^1746 ||| 2^1581) := propagate (add 1569 (c636 s h eq) (add 1557 (c302 s h eq) (add 1641 (c460 s h eq) (add 0 (c794 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c805 : Cut (present s) (2^1747) 0 := propagate (add 448 (c306 s h eq) (add 0 (c747 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c806 : Cut (present s) (2^891) (2^1746 ||| 2^1648 ||| 2^1582 ||| 2^1558 ||| 2^801) := propagate (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1747 (c805 s h eq) (add 1744 (c798 s h eq) (add 899 (c634 s h eq) (add 1569 (c636 s h eq) (add 1581 (c803 s h eq) (add 1642 (c804 s h eq) (add 1570 (c7 s h) (add 803 (c770 s h eq) (add 1641 (c657 s h eq) (add 1557 (c645 s h eq) (add 0 (c794 s h eq) (nil (present s))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c807 : Cut (present s) (2^1570) (2^891 ||| 2^825 ||| 2^801) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 813 (c479 s h eq) (add 897 (c732 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c808 : Cut (present s) 0 (2^1746 ||| 2^1648 ||| 2^1582 ||| 2^1558 ||| 2^825 ||| 2^801) := propagate (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1747 (c805 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 891 (c806 s h eq) (add 1744 (c798 s h eq) (add 1570 (c807 s h eq) (add 1642 (c7 s h) (add 1557 (c302 s h eq) (add 899 (c435 s h eq) (add 1641 (c460 s h eq) (add 1647 (c603 s h eq) (add 897 (c742 s h eq) (add 803 (c771 s h eq) (add 813 (c3 s h) (add 1743 (c578 s h eq) (add 1569 (c475 s h eq) (add 1581 (c6 s h) (add 0 (c476 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c809 : Cut (present s) 0 (2^1746 ||| 2^1648 ||| 2^1582 ||| 2^1558 ||| 2^801) := propagate (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1747 (c805 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1744 (c798 s h eq) (add 825 (c808 s h eq) (add 1570 (c492 s h eq) (add 1642 (c493 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c810 : Cut (present s) (2^897 ||| 2^1582) (2^1746) := propagate (add 497 (c98 s h eq) (add 491 (c95 s h eq) (add 629 (c123 s h eq) (add 722 (c139 s h eq) (add 461 (c88 s h eq) (add 725 (c142 s h eq) (add 554 (c113 s h eq) (add 677 (c132 s h eq) (add 2081 (c283 s h eq) (add 542 (c108 s h eq) (add 2075 (c282 s h eq) (add 536 (c105 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 448 (c377 s h eq) (add 538 (c629 s h eq) (add 544 (c777 s h eq) (add 557 (c429 s h eq) (add 533 (c389 s h eq) (add 449 (c425 s h eq) (add 545 (c428 s h eq) (add 443 (c687 s h eq) (add 509 (c426 s h eq) (add 539 (c2 s h) (add 899 (c432 s h eq) (add 1641 (c459 s h eq) (add 1581 (c333 s h eq) (add 1569 (c319 s h eq) (add 1647 (c729 s h eq) (add 1743 (c730 s h eq) (add 803 (c760 s h eq) (add 1557 (c6 s h) (add 0 (c646 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c811 : Cut (present s) (2^1582) (2^1746 ||| 2^801) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 1569 (c319 s h eq) (add 1581 (c333 s h eq) (add 448 (c377 s h eq) (add 1641 (c459 s h eq) (add 813 (c480 s h eq) (add 538 (c629 s h eq) (add 544 (c777 s h eq) (add 827 (c346 s h eq) (add 825 (c484 s h eq) (add 897 (c810 s h eq) (add 891 (c3 s h) (add 1557 (c794 s h eq) (add 803 (c790 s h eq) (add 0 (c646 s h eq) (nil (present s))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c812 : Cut (present s) (2^891 ||| 2^1558) (2^1746) := propagate (add 1641 (c458 s h eq) (add 827 (c349 s h eq) (add 1557 (c299 s h eq) (add 1569 (c636 s h eq) (add 803 (c790 s h eq) (add 1581 (c794 s h eq) (add 0 (c648 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c813 : Cut (present s) (2^1558 ||| 2^1581) (2^891 ||| 2^801) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 825 (c491 s h eq) (add 813 (c476 s h eq) (add 803 (c648 s h eq) (add 897 (c3 s h) (add 899 (c780 s h eq) (add 0 (c727 s h eq) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c814 : Cut (present s) (2^899) (2^891 ||| 2^825 ||| 2^801) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 813 (c474 s h eq) (add 897 (c727 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c815 : Cut (present s) 0 (2^1746 ||| 2^1648 ||| 2^1582 ||| 2^801) := propagate (add 873 (c166 s h eq) (add 894 (c172 s h eq) (add 990 (c193 s h eq) (add 987 (c190 s h eq) (add 849 (c159 s h eq) (add 993 (c194 s h eq) (add 846 (c156 s h eq) (add 843 (c153 s h eq) (add 969 (c185 s h eq) (add 1233 (c212 s h eq) (add 2349 (c284 s h eq) (add 810 (c150 s h eq) (add 807 (c148 s h eq) (add 789 (c145 s h eq) (add 1281 (c213 s h eq) (add 1650 (c240 s h eq) (add 1653 (c243 s h eq) (add 2037 (c281 s h eq) (add 1749 (c260 s h eq) (add 1737 (c257 s h eq) (add 1989 (c280 s h eq) (add 1605 (c230 s h eq) (add 1602 (c227 s h eq) (add 1599 (c224 s h eq) (add 1593 (c221 s h eq) (add 1578 (c218 s h eq) (add 1575 (c216 s h eq) (add 1558 (c809 s h eq) (add 1557 (c299 s h eq) (add 1641 (c458 s h eq) (add 825 (c491 s h eq) (add 1647 (c602 s h eq) (add 891 (c812 s h eq) (add 1581 (c813 s h eq) (add 899 (c814 s h eq) (add 803 (c780 s h eq) (add 1743 (c578 s h eq) (add 1569 (c6 s h) (add 813 (c475 s h eq) (add 897 (c728 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c816 : Cut (present s) 0 (2^1746 ||| 2^1648 ||| 2^801) := propagate (add 1582 (c811 s h eq) (add 0 (c815 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c817 : Cut (present s) (2^442 ||| 2^891 ||| 2^1558 ||| 2^1746) (2^509) := propagate (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 533 (c678 s h eq) (add 545 (c706 s h eq) (add 557 (c662 s h eq) (add 443 (c660 s h eq) (add 539 (c661 s h eq) (add 449 (c670 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c818 : Cut (present s) (2^538 ||| 2^1746) (2^533 ||| 2^509) := propagate (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 545 (c706 s h eq) (add 557 (c662 s h eq) (add 443 (c623 s h eq) (add 449 (c624 s h eq) (add 539 (c626 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c819 : Cut (present s) (2^1558 ||| 2^1746) (2^801) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 535 (c104 s h eq) (add 1306 (c214 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 1324 (c215 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 897 (c731 s h eq) (add 545 (c706 s h eq) (add 557 (c662 s h eq) (add 544 (c658 s h eq) (add 899 (c517 s h eq) (add 813 (c478 s h eq) (add 825 (c491 s h eq) (add 803 (c780 s h eq) (add 891 (c3 s h) (add 508 (c638 s h eq) (add 509 (c639 s h eq) (add 533 (c678 s h eq) (add 532 (c707 s h eq) (add 442 (c817 s h eq) (add 538 (c818 s h eq) (add 448 (c1 s h) (add 449 (c373 s h eq) (add 539 (c374 s h eq) (add 443 (c686 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c820 : Cut (present s) (2^976) (2^1744 ||| 2^1648 ||| 2^1582 ||| 2^1558) := propagate (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1747 (c805 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1570 (c600 s h eq) (add 1642 (c601 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c821 : Cut (present s) (2^448 ||| 2^835 ||| 2^891 ||| 2^1746) 0 := propagate (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 591 (c386 s h eq) (add 537 (c384 s h eq) (add 534 (c383 s h eq) (add 453 (c382 s h eq) (add 447 (c381 s h eq) (add 539 (c374 s h eq) (add 449 (c373 s h eq) (add 509 (c718 s h eq) (add 696 (c652 s h eq) (add 603 (c651 s h eq) (add 507 (c643 s h eq) (add 545 (c706 s h eq) (add 557 (c662 s h eq) (add 513 (c659 s h eq) (add 543 (c532 s h eq) (add 531 (c530 s h eq) (add 417 (c522 s h eq) (add 699 (c394 s h eq) (add 443 (c689 s h eq) (add 441 (c0 s h) (add 533 (c2 s h) (add 0 (c699 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c822 : Cut (present s) (2^803 ||| 2^1570 ||| 2^1746) (2^1667 ||| 2^1664 ||| 2^1661 ||| 2^1583 ||| 2^1559) := propagate (add 1793 (c272 s h eq) (add 1796 (c273 s h eq) (add 1670 (c246 s h eq) (add 1799 (c274 s h eq) (add 1673 (c247 s h eq) (add 1676 (c248 s h eq) (add 1679 (c249 s h eq) (add 1685 (c250 s h eq) (add 1688 (c251 s h eq) (add 2075 (c282 s h eq) (add 1691 (c252 s h eq) (add 1694 (c253 s h eq) (add 2081 (c283 s h eq) (add 1697 (c254 s h eq) (add 1700 (c255 s h eq) (add 1703 (c256 s h eq) (add 1832 (c275 s h eq) (add 1835 (c276 s h eq) (add 1580 (c220 s h eq) (add 2351 (c286 s h eq) (add 1838 (c277 s h eq) (add 1841 (c788 s h eq) (add 1844 (c278 s h eq) (add 1847 (c279 s h eq) (add 1595 (c223 s h eq) (add 1601 (c226 s h eq) (add 1604 (c229 s h eq) (add 1607 (c232 s h eq) (add 1739 (c259 s h eq) (add 1613 (c233 s h eq) (add 1616 (c234 s h eq) (add 2387 (c288 s h eq) (add 1619 (c235 s h eq) (add 1622 (c236 s h eq) (add 1751 (c262 s h eq) (add 1625 (c237 s h eq) (add 1628 (c238 s h eq) (add 1757 (c263 s h eq) (add 2435 (c290 s h eq) (add 1631 (c239 s h eq) (add 1760 (c264 s h eq) (add 2531 (c292 s h eq) (add 1763 (c265 s h eq) (add 1766 (c266 s h eq) (add 1769 (c267 s h eq) (add 1790 (c271 s h eq) (add 1652 (c242 s h eq) (add 1781 (c268 s h eq) (add 1655 (c245 s h eq) (add 1784 (c269 s h eq) (add 1787 (c270 s h eq) (add 1829 (c526 s h eq) (add 1649 (c467 s h eq) (add 1748 (c525 s h eq) (add 1745 (c524 s h eq) (add 1577 (c519 s h eq) (add 1571 (c700 s h eq) (add 1643 (c702 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c823 : Cut (present s) (2^448 ||| 2^533 ||| 2^803 ||| 2^891 ||| 2^1746) (2^1664 ||| 2^1648 ||| 2^1582 ||| 2^1558) := propagate (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1747 (c805 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1793 (c272 s h eq) (add 1796 (c273 s h eq) (add 1670 (c246 s h eq) (add 1799 (c274 s h eq) (add 1673 (c247 s h eq) (add 1676 (c248 s h eq) (add 1679 (c249 s h eq) (add 1685 (c250 s h eq) (add 1688 (c251 s h eq) (add 2075 (c282 s h eq) (add 1691 (c252 s h eq) (add 1694 (c253 s h eq) (add 2081 (c283 s h eq) (add 1697 (c254 s h eq) (add 1700 (c255 s h eq) (add 1703 (c256 s h eq) (add 1832 (c275 s h eq) (add 1835 (c276 s h eq) (add 1580 (c220 s h eq) (add 2351 (c286 s h eq) (add 1838 (c277 s h eq) (add 1841 (c788 s h eq) (add 1844 (c278 s h eq) (add 1847 (c279 s h eq) (add 1595 (c223 s h eq) (add 1601 (c226 s h eq) (add 1604 (c229 s h eq) (add 1607 (c232 s h eq) (add 1739 (c259 s h eq) (add 1613 (c233 s h eq) (add 1616 (c234 s h eq) (add 2387 (c288 s h eq) (add 1619 (c235 s h eq) (add 1622 (c236 s h eq) (add 1751 (c262 s h eq) (add 1625 (c237 s h eq) (add 1628 (c238 s h eq) (add 1757 (c263 s h eq) (add 2435 (c290 s h eq) (add 1631 (c239 s h eq) (add 1760 (c264 s h eq) (add 2531 (c292 s h eq) (add 1763 (c265 s h eq) (add 1766 (c266 s h eq) (add 1769 (c267 s h eq) (add 1790 (c271 s h eq) (add 1652 (c242 s h eq) (add 1781 (c268 s h eq) (add 1655 (c245 s h eq) (add 1784 (c269 s h eq) (add 1787 (c270 s h eq) (add 591 (c386 s h eq) (add 537 (c384 s h eq) (add 534 (c383 s h eq) (add 453 (c382 s h eq) (add 447 (c381 s h eq) (add 1829 (c526 s h eq) (add 1649 (c467 s h eq) (add 696 (c652 s h eq) (add 603 (c651 s h eq) (add 507 (c643 s h eq) (add 1744 (c672 s h eq) (add 513 (c659 s h eq) (add 543 (c532 s h eq) (add 531 (c530 s h eq) (add 1748 (c525 s h eq) (add 1745 (c524 s h eq) (add 417 (c522 s h eq) (add 1577 (c519 s h eq) (add 441 (c699 s h eq) (add 1583 (c520 s h eq) (add 1559 (c680 s h eq) (add 1661 (c698 s h eq) (add 699 (c0 s h) (add 1667 (c677 s h eq) (add 1570 (c822 s h eq) (add 1642 (c7 s h) (add 1643 (c703 s h eq) (add 1571 (c701 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c824 : Cut (present s) (2^448 ||| 2^803 ||| 2^838 ||| 2^891 ||| 2^1746) (2^1648 ||| 2^1582 ||| 2^1558) := propagate (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 591 (c386 s h eq) (add 537 (c384 s h eq) (add 534 (c383 s h eq) (add 453 (c382 s h eq) (add 447 (c381 s h eq) (add 539 (c374 s h eq) (add 449 (c373 s h eq) (add 509 (c718 s h eq) (add 696 (c652 s h eq) (add 603 (c651 s h eq) (add 507 (c643 s h eq) (add 545 (c706 s h eq) (add 557 (c662 s h eq) (add 513 (c659 s h eq) (add 543 (c532 s h eq) (add 531 (c530 s h eq) (add 417 (c522 s h eq) (add 1664 (c401 s h eq) (add 533 (c823 s h eq) (add 443 (c2 s h) (add 441 (c692 s h eq) (add 699 (c696 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c825 : Cut (present s) (2^448 ||| 2^803 ||| 2^891 ||| 2^1746) (2^1648 ||| 2^1582 ||| 2^1558) := propagate (add 901 (c175 s h eq) (add 904 (c176 s h eq) (add 1033 (c202 s h eq) (add 907 (c177 s h eq) (add 1036 (c203 s h eq) (add 910 (c178 s h eq) (add 1039 (c204 s h eq) (add 1042 (c205 s h eq) (add 790 (c146 s h eq) (add 919 (c179 s h eq) (add 1306 (c214 s h eq) (add 922 (c180 s h eq) (add 1324 (c215 s h eq) (add 1063 (c206 s h eq) (add 937 (c181 s h eq) (add 1066 (c207 s h eq) (add 811 (c151 s h eq) (add 940 (c182 s h eq) (add 2350 (c285 s h eq) (add 943 (c183 s h eq) (add 946 (c184 s h eq) (add 1081 (c208 s h eq) (add 1084 (c209 s h eq) (add 1087 (c210 s h eq) (add 1090 (c211 s h eq) (add 2374 (c287 s h eq) (add 970 (c186 s h eq) (add 844 (c154 s h eq) (add 847 (c157 s h eq) (add 850 (c160 s h eq) (add 979 (c188 s h eq) (add 2518 (c291 s h eq) (add 853 (c162 s h eq) (add 982 (c189 s h eq) (add 856 (c163 s h eq) (add 859 (c164 s h eq) (add 988 (c191 s h eq) (add 862 (c165 s h eq) (add 2422 (c289 s h eq) (add 994 (c195 s h eq) (add 997 (c197 s h eq) (add 1000 (c198 s h eq) (add 874 (c167 s h eq) (add 880 (c169 s h eq) (add 883 (c170 s h eq) (add 1012 (c199 s h eq) (add 1018 (c201 s h eq) (add 886 (c171 s h eq) (add 1015 (c200 s h eq) (add 895 (c173 s h eq) (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 802 (c642 s h eq) (add 509 (c718 s h eq) (add 892 (c653 s h eq) (add 696 (c652 s h eq) (add 603 (c651 s h eq) (add 507 (c643 s h eq) (add 1744 (c672 s h eq) (add 976 (c820 s h eq) (add 545 (c706 s h eq) (add 557 (c662 s h eq) (add 513 (c659 s h eq) (add 991 (c586 s h eq) (add 916 (c585 s h eq) (add 898 (c584 s h eq) (add 832 (c583 s h eq) (add 814 (c582 s h eq) (add 808 (c581 s h eq) (add 543 (c532 s h eq) (add 531 (c530 s h eq) (add 417 (c522 s h eq) (add 449 (c373 s h eq) (add 539 (c374 s h eq) (add 826 (c380 s h eq) (add 447 (c381 s h eq) (add 453 (c382 s h eq) (add 534 (c383 s h eq) (add 537 (c384 s h eq) (add 591 (c386 s h eq) (add 835 (c821 s h eq) (add 838 (c824 s h eq) (add 1060 (c4 s h) (add 699 (c398 s h eq) (add 443 (c690 s h eq) (add 441 (c0 s h) (add 533 (c2 s h) (add 0 (c699 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c826 : Cut (present s) (2^442 ||| 2^1746) (2^976 ||| 2^892 ||| 2^838 ||| 2^802) := propagate (add 901 (c175 s h eq) (add 904 (c176 s h eq) (add 1033 (c202 s h eq) (add 907 (c177 s h eq) (add 1036 (c203 s h eq) (add 910 (c178 s h eq) (add 1039 (c204 s h eq) (add 1042 (c205 s h eq) (add 790 (c146 s h eq) (add 919 (c179 s h eq) (add 1306 (c214 s h eq) (add 922 (c180 s h eq) (add 1324 (c215 s h eq) (add 1063 (c206 s h eq) (add 937 (c181 s h eq) (add 1066 (c207 s h eq) (add 811 (c151 s h eq) (add 940 (c182 s h eq) (add 2350 (c285 s h eq) (add 943 (c183 s h eq) (add 946 (c184 s h eq) (add 1081 (c208 s h eq) (add 1084 (c209 s h eq) (add 1087 (c210 s h eq) (add 1090 (c211 s h eq) (add 2374 (c287 s h eq) (add 970 (c186 s h eq) (add 844 (c154 s h eq) (add 847 (c157 s h eq) (add 850 (c160 s h eq) (add 979 (c188 s h eq) (add 2518 (c291 s h eq) (add 853 (c162 s h eq) (add 982 (c189 s h eq) (add 856 (c163 s h eq) (add 859 (c164 s h eq) (add 988 (c191 s h eq) (add 862 (c165 s h eq) (add 2422 (c289 s h eq) (add 994 (c195 s h eq) (add 997 (c197 s h eq) (add 1000 (c198 s h eq) (add 874 (c167 s h eq) (add 880 (c169 s h eq) (add 883 (c170 s h eq) (add 1012 (c199 s h eq) (add 1018 (c201 s h eq) (add 886 (c171 s h eq) (add 1015 (c200 s h eq) (add 895 (c173 s h eq) (add 991 (c586 s h eq) (add 916 (c585 s h eq) (add 898 (c584 s h eq) (add 832 (c583 s h eq) (add 814 (c582 s h eq) (add 808 (c581 s h eq) (add 826 (c663 s h eq) (add 835 (c664 s h eq) (add 1060 (c679 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c827 : Cut (present s) (2^532 ||| 2^826 ||| 2^891 ||| 2^1746) 0 := propagate (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 443 (c688 s h eq) (add 449 (c411 s h eq) (add 509 (c718 s h eq) (add 545 (c706 s h eq) (add 557 (c662 s h eq) (add 539 (c365 s h eq) (add 533 (c705 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c828 : Cut (present s) (2^538 ||| 2^1746) (2^509) := propagate (add 533 (c625 s h eq) (add 0 (c818 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c829 : Cut (present s) (2^532 ||| 2^891 ||| 2^1746) (2^1060 ||| 2^976 ||| 2^838 ||| 2^802) := propagate (add 901 (c175 s h eq) (add 904 (c176 s h eq) (add 1033 (c202 s h eq) (add 907 (c177 s h eq) (add 1036 (c203 s h eq) (add 910 (c178 s h eq) (add 1039 (c204 s h eq) (add 1042 (c205 s h eq) (add 790 (c146 s h eq) (add 919 (c179 s h eq) (add 1306 (c214 s h eq) (add 922 (c180 s h eq) (add 1324 (c215 s h eq) (add 1063 (c206 s h eq) (add 937 (c181 s h eq) (add 1066 (c207 s h eq) (add 811 (c151 s h eq) (add 940 (c182 s h eq) (add 2350 (c285 s h eq) (add 943 (c183 s h eq) (add 946 (c184 s h eq) (add 1081 (c208 s h eq) (add 1084 (c209 s h eq) (add 1087 (c210 s h eq) (add 1090 (c211 s h eq) (add 2374 (c287 s h eq) (add 970 (c186 s h eq) (add 844 (c154 s h eq) (add 847 (c157 s h eq) (add 850 (c160 s h eq) (add 979 (c188 s h eq) (add 2518 (c291 s h eq) (add 853 (c162 s h eq) (add 982 (c189 s h eq) (add 856 (c163 s h eq) (add 859 (c164 s h eq) (add 988 (c191 s h eq) (add 862 (c165 s h eq) (add 2422 (c289 s h eq) (add 994 (c195 s h eq) (add 997 (c197 s h eq) (add 1000 (c198 s h eq) (add 874 (c167 s h eq) (add 880 (c169 s h eq) (add 883 (c170 s h eq) (add 1012 (c199 s h eq) (add 1018 (c201 s h eq) (add 886 (c171 s h eq) (add 1015 (c200 s h eq) (add 895 (c173 s h eq) (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 826 (c827 s h eq) (add 533 (c705 s h eq) (add 537 (c590 s h eq) (add 539 (c365 s h eq) (add 509 (c718 s h eq) (add 892 (c653 s h eq) (add 545 (c706 s h eq) (add 557 (c662 s h eq) (add 991 (c586 s h eq) (add 916 (c585 s h eq) (add 898 (c584 s h eq) (add 832 (c583 s h eq) (add 814 (c582 s h eq) (add 808 (c581 s h eq) (add 531 (c530 s h eq) (add 835 (c4 s h) (add 591 (c620 s h eq) (add 443 (c689 s h eq) (add 449 (c2 s h) (add 534 (c416 s h eq) (add 441 (c714 s h eq) (add 0 (c801 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c830 : Cut (present s) (2^1060 ||| 2^1746) (2^539 ||| 2^533 ||| 2^509) := propagate (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 545 (c706 s h eq) (add 557 (c662 s h eq) (add 449 (c674 s h eq) (add 443 (c690 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c831 : Cut (present s) (2^443 ||| 2^803 ||| 2^838) (2^1744 ||| 2^1648 ||| 2^1582 ||| 2^1558) := propagate (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1747 (c805 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1570 (c711 s h eq) (add 1642 (c712 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c832 : Cut (present s) (2^532 ||| 2^803 ||| 2^891 ||| 2^1746) (2^1648 ||| 2^1582 ||| 2^1558) := propagate (add 536 (c105 s h eq) (add 542 (c108 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1747 (c805 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1793 (c272 s h eq) (add 1796 (c273 s h eq) (add 1670 (c246 s h eq) (add 1799 (c274 s h eq) (add 1673 (c247 s h eq) (add 1676 (c248 s h eq) (add 1679 (c249 s h eq) (add 1685 (c250 s h eq) (add 1688 (c251 s h eq) (add 2075 (c282 s h eq) (add 1691 (c252 s h eq) (add 1694 (c253 s h eq) (add 2081 (c283 s h eq) (add 1697 (c254 s h eq) (add 1700 (c255 s h eq) (add 1703 (c256 s h eq) (add 1832 (c275 s h eq) (add 1835 (c276 s h eq) (add 1580 (c220 s h eq) (add 2351 (c286 s h eq) (add 1838 (c277 s h eq) (add 1841 (c788 s h eq) (add 1844 (c278 s h eq) (add 1847 (c279 s h eq) (add 1595 (c223 s h eq) (add 1601 (c226 s h eq) (add 1604 (c229 s h eq) (add 1607 (c232 s h eq) (add 1739 (c259 s h eq) (add 1613 (c233 s h eq) (add 1616 (c234 s h eq) (add 2387 (c288 s h eq) (add 1619 (c235 s h eq) (add 1622 (c236 s h eq) (add 1751 (c262 s h eq) (add 1625 (c237 s h eq) (add 1628 (c238 s h eq) (add 1757 (c263 s h eq) (add 2435 (c290 s h eq) (add 1631 (c239 s h eq) (add 1760 (c264 s h eq) (add 2531 (c292 s h eq) (add 1763 (c265 s h eq) (add 1766 (c266 s h eq) (add 1769 (c267 s h eq) (add 1790 (c271 s h eq) (add 1652 (c242 s h eq) (add 1781 (c268 s h eq) (add 1655 (c245 s h eq) (add 1784 (c269 s h eq) (add 1787 (c270 s h eq) (add 802 (c642 s h eq) (add 1829 (c526 s h eq) (add 1649 (c467 s h eq) (add 509 (c718 s h eq) (add 696 (c652 s h eq) (add 603 (c651 s h eq) (add 507 (c643 s h eq) (add 1744 (c672 s h eq) (add 976 (c820 s h eq) (add 545 (c706 s h eq) (add 557 (c662 s h eq) (add 513 (c659 s h eq) (add 543 (c532 s h eq) (add 531 (c530 s h eq) (add 1748 (c525 s h eq) (add 1745 (c524 s h eq) (add 417 (c522 s h eq) (add 1577 (c519 s h eq) (add 539 (c365 s h eq) (add 537 (c590 s h eq) (add 533 (c705 s h eq) (add 1583 (c709 s h eq) (add 1661 (c713 s h eq) (add 1559 (c708 s h eq) (add 1060 (c830 s h eq) (add 838 (c829 s h eq) (add 1664 (c401 s h eq) (add 443 (c831 s h eq) (add 449 (c2 s h) (add 447 (c414 s h eq) (add 453 (c415 s h eq) (add 534 (c416 s h eq) (add 591 (c418 s h eq) (add 441 (c714 s h eq) (add 699 (c0 s h) (add 1667 (c677 s h eq) (add 1570 (c822 s h eq) (add 1642 (c7 s h) (add 1643 (c703 s h eq) (add 1571 (c701 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c833 : Cut (present s) (2^803 ||| 2^891 ||| 2^1746) (2^1648 ||| 2^1582 ||| 2^1558) := propagate (add 535 (c104 s h eq) (add 1306 (c214 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 1324 (c215 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1747 (c805 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 509 (c718 s h eq) (add 538 (c828 s h eq) (add 508 (c722 s h eq) (add 892 (c653 s h eq) (add 1744 (c672 s h eq) (add 976 (c820 s h eq) (add 544 (c658 s h eq) (add 802 (c642 s h eq) (add 448 (c825 s h eq) (add 532 (c832 s h eq) (add 442 (c1 s h) (add 838 (c826 s h eq) (add 1570 (c683 s h eq) (add 1642 (c684 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c834 : Cut (present s) (2^891) (2^1648 ||| 2^1582 ||| 2^801) := propagate (add 1746 (c816 s h eq) (add 1558 (c819 s h eq) (add 1744 (c672 s h eq) (add 899 (c517 s h eq) (add 803 (c833 s h eq) (add 1570 (c770 s h eq) (add 0 (c799 s h eq) (nil (present s))))))))) (by decide +kernel)
include s h eq in
private theorem c835 : Cut (present s) 0 (2^1648 ||| 2^1582 ||| 2^801) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1747 (c805 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1746 (c816 s h eq) (add 1558 (c819 s h eq) (add 897 (c731 s h eq) (add 1744 (c672 s h eq) (add 813 (c478 s h eq) (add 891 (c834 s h eq) (add 825 (c3 s h) (add 1570 (c492 s h eq) (add 1642 (c493 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c836 : Cut (present s) 0 (2^1648 ||| 2^801) := propagate (add 1746 (c816 s h eq) (add 544 (c658 s h eq) (add 1582 (c835 s h eq) (add 448 (c377 s h eq) (add 538 (c629 s h eq) (add 0 (c777 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c837 : Cut (present s) (2^825 ||| 2^893 ||| 2^1648) (2^448) := propagate (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 535 (c104 s h eq) (add 1306 (c214 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 1324 (c215 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 449 (c488 s h eq) (add 443 (c487 s h eq) (add 442 (c482 s h eq) (add 545 (c509 s h eq) (add 539 (c508 s h eq) (add 544 (c441 s h eq) (add 538 (c440 s h eq) (add 557 (c422 s h eq) (add 509 (c321 s h eq) (add 508 (c507 s h eq) (add 533 (c2 s h) (add 532 (c1 s h) (add 0 (c619 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c838 : Cut (present s) (2^591 ||| 2^825 ||| 2^1648 ||| 2^1746) 0 := propagate (add 901 (c175 s h eq) (add 904 (c176 s h eq) (add 1033 (c202 s h eq) (add 907 (c177 s h eq) (add 1036 (c203 s h eq) (add 910 (c178 s h eq) (add 1039 (c204 s h eq) (add 1042 (c205 s h eq) (add 790 (c146 s h eq) (add 919 (c179 s h eq) (add 1306 (c214 s h eq) (add 922 (c180 s h eq) (add 1324 (c215 s h eq) (add 1063 (c206 s h eq) (add 937 (c181 s h eq) (add 1066 (c207 s h eq) (add 811 (c151 s h eq) (add 940 (c182 s h eq) (add 2350 (c285 s h eq) (add 943 (c183 s h eq) (add 946 (c184 s h eq) (add 1081 (c208 s h eq) (add 1084 (c209 s h eq) (add 1087 (c210 s h eq) (add 1090 (c211 s h eq) (add 2374 (c287 s h eq) (add 970 (c186 s h eq) (add 844 (c154 s h eq) (add 847 (c157 s h eq) (add 850 (c160 s h eq) (add 979 (c188 s h eq) (add 2518 (c291 s h eq) (add 853 (c162 s h eq) (add 982 (c189 s h eq) (add 856 (c163 s h eq) (add 859 (c164 s h eq) (add 988 (c191 s h eq) (add 862 (c165 s h eq) (add 2422 (c289 s h eq) (add 994 (c195 s h eq) (add 997 (c197 s h eq) (add 1000 (c198 s h eq) (add 874 (c167 s h eq) (add 880 (c169 s h eq) (add 883 (c170 s h eq) (add 1012 (c199 s h eq) (add 1018 (c201 s h eq) (add 886 (c171 s h eq) (add 1015 (c200 s h eq) (add 895 (c173 s h eq) (add 838 (c499 s h eq) (add 835 (c498 s h eq) (add 826 (c496 s h eq) (add 991 (c586 s h eq) (add 916 (c585 s h eq) (add 832 (c583 s h eq) (add 898 (c447 s h eq) (add 814 (c444 s h eq) (add 808 (c443 s h eq) (add 802 (c442 s h eq) (add 892 (c362 s h eq) (add 976 (c533 s h eq) (add 1060 (c621 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c839 : Cut (present s) (2^532 ||| 2^1648 ||| 2^1746) (2^1829 ||| 2^1667 ||| 2^838 ||| 2^835 ||| 2^826 ||| 2^603 ||| 2^591 ||| 2^449 ||| 2^443 ||| 2^441 ||| 2^57) := propagate (add 536 (c105 s h eq) (add 542 (c108 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 901 (c175 s h eq) (add 904 (c176 s h eq) (add 1033 (c202 s h eq) (add 907 (c177 s h eq) (add 1036 (c203 s h eq) (add 910 (c178 s h eq) (add 1039 (c204 s h eq) (add 1042 (c205 s h eq) (add 790 (c146 s h eq) (add 919 (c179 s h eq) (add 1306 (c214 s h eq) (add 922 (c180 s h eq) (add 1324 (c215 s h eq) (add 1063 (c206 s h eq) (add 937 (c181 s h eq) (add 1066 (c207 s h eq) (add 811 (c151 s h eq) (add 940 (c182 s h eq) (add 2350 (c285 s h eq) (add 943 (c183 s h eq) (add 946 (c184 s h eq) (add 1081 (c208 s h eq) (add 1084 (c209 s h eq) (add 1087 (c210 s h eq) (add 1090 (c211 s h eq) (add 2374 (c287 s h eq) (add 970 (c186 s h eq) (add 844 (c154 s h eq) (add 847 (c157 s h eq) (add 850 (c160 s h eq) (add 979 (c188 s h eq) (add 2518 (c291 s h eq) (add 853 (c162 s h eq) (add 982 (c189 s h eq) (add 856 (c163 s h eq) (add 859 (c164 s h eq) (add 988 (c191 s h eq) (add 862 (c165 s h eq) (add 2422 (c289 s h eq) (add 994 (c195 s h eq) (add 997 (c197 s h eq) (add 1000 (c198 s h eq) (add 874 (c167 s h eq) (add 880 (c169 s h eq) (add 883 (c170 s h eq) (add 1012 (c199 s h eq) (add 1018 (c201 s h eq) (add 886 (c171 s h eq) (add 1015 (c200 s h eq) (add 895 (c173 s h eq) (add 1793 (c272 s h eq) (add 1796 (c273 s h eq) (add 1670 (c246 s h eq) (add 1799 (c274 s h eq) (add 1673 (c247 s h eq) (add 1676 (c248 s h eq) (add 1679 (c249 s h eq) (add 1685 (c250 s h eq) (add 1688 (c251 s h eq) (add 2075 (c282 s h eq) (add 1691 (c252 s h eq) (add 1694 (c253 s h eq) (add 2081 (c283 s h eq) (add 1697 (c254 s h eq) (add 1700 (c255 s h eq) (add 1703 (c256 s h eq) (add 1832 (c275 s h eq) (add 1835 (c276 s h eq) (add 1580 (c220 s h eq) (add 2351 (c286 s h eq) (add 1838 (c277 s h eq) (add 1841 (c788 s h eq) (add 1844 (c278 s h eq) (add 1847 (c279 s h eq) (add 1595 (c223 s h eq) (add 1601 (c226 s h eq) (add 1604 (c229 s h eq) (add 1607 (c232 s h eq) (add 1739 (c259 s h eq) (add 1613 (c233 s h eq) (add 1616 (c234 s h eq) (add 2387 (c288 s h eq) (add 1619 (c235 s h eq) (add 1622 (c236 s h eq) (add 1751 (c262 s h eq) (add 1625 (c237 s h eq) (add 1628 (c238 s h eq) (add 1757 (c263 s h eq) (add 2435 (c290 s h eq) (add 1631 (c239 s h eq) (add 1760 (c264 s h eq) (add 2531 (c292 s h eq) (add 1763 (c265 s h eq) (add 1766 (c266 s h eq) (add 1769 (c267 s h eq) (add 1790 (c271 s h eq) (add 1652 (c242 s h eq) (add 1781 (c268 s h eq) (add 1655 (c245 s h eq) (add 1784 (c269 s h eq) (add 1787 (c270 s h eq) (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 9 (c10 s h eq) (add 15 (c11 s h eq) (add 18 (c12 s h eq) (add 21 (c13 s h eq) (add 36 (c14 s h eq) (add 72 (c15 s h eq) (add 75 (c16 s h eq) (add 78 (c17 s h eq) (add 84 (c18 s h eq) (add 87 (c19 s h eq) (add 90 (c20 s h eq) (add 93 (c21 s h eq) (add 99 (c22 s h eq) (add 102 (c23 s h eq) (add 105 (c24 s h eq) (add 108 (c25 s h eq) (add 111 (c26 s h eq) (add 114 (c27 s h eq) (add 117 (c28 s h eq) (add 132 (c29 s h eq) (add 135 (c30 s h eq) (add 138 (c31 s h eq) (add 141 (c32 s h eq) (add 156 (c33 s h eq) (add 162 (c34 s h eq) (add 165 (c35 s h eq) (add 168 (c36 s h eq) (add 171 (c37 s h eq) (add 174 (c38 s h eq) (add 180 (c39 s h eq) (add 183 (c40 s h eq) (add 186 (c41 s h eq) (add 189 (c42 s h eq) (add 195 (c43 s h eq) (add 198 (c44 s h eq) (add 201 (c45 s h eq) (add 213 (c46 s h eq) (add 225 (c47 s h eq) (add 237 (c48 s h eq) (add 240 (c49 s h eq) (add 243 (c50 s h eq) (add 246 (c51 s h eq) (add 249 (c52 s h eq) (add 252 (c53 s h eq) (add 255 (c54 s h eq) (add 258 (c55 s h eq) (add 261 (c56 s h eq) (add 264 (c57 s h eq) (add 267 (c58 s h eq) (add 270 (c59 s h eq) (add 273 (c60 s h eq) (add 276 (c61 s h eq) (add 279 (c62 s h eq) (add 282 (c63 s h eq) (add 285 (c64 s h eq) (add 288 (c65 s h eq) (add 291 (c66 s h eq) (add 294 (c67 s h eq) (add 297 (c68 s h eq) (add 300 (c69 s h eq) (add 345 (c82 s h eq) (add 306 (c70 s h eq) (add 309 (c71 s h eq) (add 312 (c72 s h eq) (add 342 (c81 s h eq) (add 318 (c73 s h eq) (add 321 (c74 s h eq) (add 324 (c75 s h eq) (add 327 (c76 s h eq) (add 330 (c77 s h eq) (add 333 (c78 s h eq) (add 336 (c79 s h eq) (add 339 (c80 s h eq) (add 513 (c659 s h eq) (add 991 (c586 s h eq) (add 916 (c585 s h eq) (add 832 (c583 s h eq) (add 234 (c567 s h eq) (add 222 (c564 s h eq) (add 219 (c563 s h eq) (add 204 (c559 s h eq) (add 159 (c557 s h eq) (add 45 (c540 s h eq) (add 33 (c537 s h eq) (add 543 (c532 s h eq) (add 531 (c530 s h eq) (add 1745 (c524 s h eq) (add 417 (c522 s h eq) (add 1577 (c519 s h eq) (add 27 (c535 s h eq) (add 545 (c509 s h eq) (add 539 (c508 s h eq) (add 898 (c447 s h eq) (add 814 (c444 s h eq) (add 808 (c443 s h eq) (add 802 (c442 s h eq) (add 557 (c422 s h eq) (add 1748 (c407 s h eq) (add 1649 (c405 s h eq) (add 1643 (c404 s h eq) (add 1571 (c403 s h eq) (add 1559 (c402 s h eq) (add 892 (c362 s h eq) (add 696 (c419 s h eq) (add 537 (c590 s h eq) (add 1583 (c709 s h eq) (add 533 (c792 s h eq) (add 509 (c2 s h) (add 1060 (c587 s h eq) (add 507 (c589 s h eq) (add 699 (c591 s h eq) (add 123 (c592 s h eq) (add 147 (c594 s h eq) (add 153 (c595 s h eq) (add 315 (c596 s h eq) (add 1661 (c580 s h eq) (add 976 (c4 s h) (add 1664 (c8 s h) (add 81 (c548 s h eq) (add 453 (c528 s h eq) (add 534 (c531 s h eq) (add 30 (c536 s h eq) (add 42 (c539 s h eq) (add 54 (c542 s h eq) (add 66 (c546 s h eq) (add 69 (c547 s h eq) (add 120 (c549 s h eq) (add 126 (c551 s h eq) (add 129 (c552 s h eq) (add 150 (c555 s h eq) (add 177 (c558 s h eq) (add 210 (c561 s h eq) (add 216 (c562 s h eq) (add 228 (c565 s h eq) (add 231 (c566 s h eq) (add 303 (c568 s h eq) (add 447 (c0 s h) (add 39 (c538 s h eq) (add 51 (c541 s h eq) (add 60 (c544 s h eq) (add 63 (c545 s h eq) (add 207 (c560 s h eq) (add 144 (c593 s h eq) (add 0 (c9 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c840 : Cut (present s) (2^825 ||| 2^1648 ||| 2^1746) (2^448) := propagate (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 535 (c104 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 536 (c105 s h eq) (add 542 (c108 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 901 (c175 s h eq) (add 904 (c176 s h eq) (add 1033 (c202 s h eq) (add 907 (c177 s h eq) (add 1036 (c203 s h eq) (add 910 (c178 s h eq) (add 1039 (c204 s h eq) (add 1042 (c205 s h eq) (add 790 (c146 s h eq) (add 919 (c179 s h eq) (add 1306 (c214 s h eq) (add 922 (c180 s h eq) (add 1324 (c215 s h eq) (add 1063 (c206 s h eq) (add 937 (c181 s h eq) (add 1066 (c207 s h eq) (add 811 (c151 s h eq) (add 940 (c182 s h eq) (add 2350 (c285 s h eq) (add 943 (c183 s h eq) (add 946 (c184 s h eq) (add 1081 (c208 s h eq) (add 1084 (c209 s h eq) (add 1087 (c210 s h eq) (add 1090 (c211 s h eq) (add 2374 (c287 s h eq) (add 970 (c186 s h eq) (add 844 (c154 s h eq) (add 847 (c157 s h eq) (add 850 (c160 s h eq) (add 979 (c188 s h eq) (add 2518 (c291 s h eq) (add 853 (c162 s h eq) (add 982 (c189 s h eq) (add 856 (c163 s h eq) (add 859 (c164 s h eq) (add 988 (c191 s h eq) (add 862 (c165 s h eq) (add 2422 (c289 s h eq) (add 994 (c195 s h eq) (add 997 (c197 s h eq) (add 1000 (c198 s h eq) (add 874 (c167 s h eq) (add 880 (c169 s h eq) (add 883 (c170 s h eq) (add 1012 (c199 s h eq) (add 1018 (c201 s h eq) (add 886 (c171 s h eq) (add 1015 (c200 s h eq) (add 895 (c173 s h eq) (add 1793 (c272 s h eq) (add 1796 (c273 s h eq) (add 1670 (c246 s h eq) (add 1799 (c274 s h eq) (add 1673 (c247 s h eq) (add 1676 (c248 s h eq) (add 1679 (c249 s h eq) (add 1685 (c250 s h eq) (add 1688 (c251 s h eq) (add 2075 (c282 s h eq) (add 1691 (c252 s h eq) (add 1694 (c253 s h eq) (add 2081 (c283 s h eq) (add 1697 (c254 s h eq) (add 1700 (c255 s h eq) (add 1703 (c256 s h eq) (add 1832 (c275 s h eq) (add 1835 (c276 s h eq) (add 1580 (c220 s h eq) (add 2351 (c286 s h eq) (add 1838 (c277 s h eq) (add 1841 (c788 s h eq) (add 1844 (c278 s h eq) (add 1847 (c279 s h eq) (add 1595 (c223 s h eq) (add 1601 (c226 s h eq) (add 1604 (c229 s h eq) (add 1607 (c232 s h eq) (add 1739 (c259 s h eq) (add 1613 (c233 s h eq) (add 1616 (c234 s h eq) (add 2387 (c288 s h eq) (add 1619 (c235 s h eq) (add 1622 (c236 s h eq) (add 1751 (c262 s h eq) (add 1625 (c237 s h eq) (add 1628 (c238 s h eq) (add 1757 (c263 s h eq) (add 2435 (c290 s h eq) (add 1631 (c239 s h eq) (add 1760 (c264 s h eq) (add 2531 (c292 s h eq) (add 1763 (c265 s h eq) (add 1766 (c266 s h eq) (add 1769 (c267 s h eq) (add 1790 (c271 s h eq) (add 1652 (c242 s h eq) (add 1781 (c268 s h eq) (add 1655 (c245 s h eq) (add 1784 (c269 s h eq) (add 1787 (c270 s h eq) (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 9 (c10 s h eq) (add 15 (c11 s h eq) (add 18 (c12 s h eq) (add 21 (c13 s h eq) (add 36 (c14 s h eq) (add 72 (c15 s h eq) (add 75 (c16 s h eq) (add 78 (c17 s h eq) (add 84 (c18 s h eq) (add 87 (c19 s h eq) (add 90 (c20 s h eq) (add 93 (c21 s h eq) (add 99 (c22 s h eq) (add 102 (c23 s h eq) (add 105 (c24 s h eq) (add 108 (c25 s h eq) (add 111 (c26 s h eq) (add 114 (c27 s h eq) (add 117 (c28 s h eq) (add 132 (c29 s h eq) (add 135 (c30 s h eq) (add 138 (c31 s h eq) (add 141 (c32 s h eq) (add 156 (c33 s h eq) (add 162 (c34 s h eq) (add 165 (c35 s h eq) (add 168 (c36 s h eq) (add 171 (c37 s h eq) (add 174 (c38 s h eq) (add 180 (c39 s h eq) (add 183 (c40 s h eq) (add 186 (c41 s h eq) (add 189 (c42 s h eq) (add 195 (c43 s h eq) (add 198 (c44 s h eq) (add 201 (c45 s h eq) (add 213 (c46 s h eq) (add 225 (c47 s h eq) (add 237 (c48 s h eq) (add 240 (c49 s h eq) (add 243 (c50 s h eq) (add 246 (c51 s h eq) (add 249 (c52 s h eq) (add 252 (c53 s h eq) (add 255 (c54 s h eq) (add 258 (c55 s h eq) (add 261 (c56 s h eq) (add 264 (c57 s h eq) (add 267 (c58 s h eq) (add 270 (c59 s h eq) (add 273 (c60 s h eq) (add 276 (c61 s h eq) (add 279 (c62 s h eq) (add 282 (c63 s h eq) (add 285 (c64 s h eq) (add 288 (c65 s h eq) (add 291 (c66 s h eq) (add 294 (c67 s h eq) (add 297 (c68 s h eq) (add 300 (c69 s h eq) (add 345 (c82 s h eq) (add 306 (c70 s h eq) (add 309 (c71 s h eq) (add 312 (c72 s h eq) (add 342 (c81 s h eq) (add 318 (c73 s h eq) (add 321 (c74 s h eq) (add 324 (c75 s h eq) (add 327 (c76 s h eq) (add 330 (c77 s h eq) (add 333 (c78 s h eq) (add 336 (c79 s h eq) (add 339 (c80 s h eq) (add 513 (c659 s h eq) (add 991 (c586 s h eq) (add 916 (c585 s h eq) (add 832 (c583 s h eq) (add 234 (c567 s h eq) (add 222 (c564 s h eq) (add 219 (c563 s h eq) (add 204 (c559 s h eq) (add 159 (c557 s h eq) (add 45 (c540 s h eq) (add 33 (c537 s h eq) (add 543 (c532 s h eq) (add 531 (c530 s h eq) (add 1745 (c524 s h eq) (add 417 (c522 s h eq) (add 1577 (c519 s h eq) (add 992 (c518 s h eq) (add 899 (c517 s h eq) (add 815 (c516 s h eq) (add 27 (c535 s h eq) (add 545 (c509 s h eq) (add 539 (c508 s h eq) (add 898 (c447 s h eq) (add 814 (c444 s h eq) (add 808 (c443 s h eq) (add 802 (c442 s h eq) (add 544 (c441 s h eq) (add 538 (c440 s h eq) (add 557 (c422 s h eq) (add 1748 (c407 s h eq) (add 1649 (c405 s h eq) (add 1643 (c404 s h eq) (add 1571 (c403 s h eq) (add 1559 (c402 s h eq) (add 892 (c362 s h eq) (add 442 (c482 s h eq) (add 827 (c486 s h eq) (add 443 (c487 s h eq) (add 449 (c488 s h eq) (add 826 (c496 s h eq) (add 835 (c498 s h eq) (add 838 (c499 s h eq) (add 441 (c501 s h eq) (add 1667 (c523 s h eq) (add 57 (c543 s h eq) (add 603 (c612 s h eq) (add 893 (c837 s h eq) (add 803 (c5 s h) (add 1829 (c526 s h eq) (add 591 (c838 s h eq) (add 532 (c839 s h eq) (add 508 (c1 s h) (add 509 (c503 s h eq) (add 1060 (c514 s h eq) (add 1661 (c521 s h eq) (add 507 (c529 s h eq) (add 699 (c534 s h eq) (add 123 (c550 s h eq) (add 147 (c554 s h eq) (add 153 (c556 s h eq) (add 315 (c569 s h eq) (add 533 (c2 s h) (add 976 (c4 s h) (add 537 (c391 s h eq) (add 696 (c392 s h eq) (add 1583 (c520 s h eq) (add 81 (c548 s h eq) (add 1664 (c8 s h) (add 453 (c528 s h eq) (add 534 (c531 s h eq) (add 30 (c536 s h eq) (add 42 (c539 s h eq) (add 54 (c542 s h eq) (add 66 (c546 s h eq) (add 69 (c547 s h eq) (add 120 (c549 s h eq) (add 126 (c551 s h eq) (add 129 (c552 s h eq) (add 150 (c555 s h eq) (add 177 (c558 s h eq) (add 210 (c561 s h eq) (add 216 (c562 s h eq) (add 228 (c565 s h eq) (add 231 (c566 s h eq) (add 303 (c568 s h eq) (add 447 (c0 s h) (add 39 (c538 s h eq) (add 51 (c541 s h eq) (add 60 (c544 s h eq) (add 63 (c545 s h eq) (add 144 (c553 s h eq) (add 207 (c560 s h eq) (add 0 (c9 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c841 : Cut (present s) (2^442 ||| 2^533 ||| 2^891 ||| 2^1648 ||| 2^1746) 0 := propagate (add 1793 (c272 s h eq) (add 1796 (c273 s h eq) (add 1670 (c246 s h eq) (add 1799 (c274 s h eq) (add 1673 (c247 s h eq) (add 1676 (c248 s h eq) (add 1679 (c249 s h eq) (add 1685 (c250 s h eq) (add 1688 (c251 s h eq) (add 2075 (c282 s h eq) (add 1691 (c252 s h eq) (add 1694 (c253 s h eq) (add 2081 (c283 s h eq) (add 1697 (c254 s h eq) (add 1700 (c255 s h eq) (add 1703 (c256 s h eq) (add 1832 (c275 s h eq) (add 1835 (c276 s h eq) (add 1580 (c220 s h eq) (add 2351 (c286 s h eq) (add 1838 (c277 s h eq) (add 1841 (c788 s h eq) (add 1844 (c278 s h eq) (add 1847 (c279 s h eq) (add 1595 (c223 s h eq) (add 1601 (c226 s h eq) (add 1604 (c229 s h eq) (add 1607 (c232 s h eq) (add 1739 (c259 s h eq) (add 1613 (c233 s h eq) (add 1616 (c234 s h eq) (add 2387 (c288 s h eq) (add 1619 (c235 s h eq) (add 1622 (c236 s h eq) (add 1751 (c262 s h eq) (add 1625 (c237 s h eq) (add 1628 (c238 s h eq) (add 1757 (c263 s h eq) (add 2435 (c290 s h eq) (add 1631 (c239 s h eq) (add 1760 (c264 s h eq) (add 2531 (c292 s h eq) (add 1763 (c265 s h eq) (add 1766 (c266 s h eq) (add 1769 (c267 s h eq) (add 1790 (c271 s h eq) (add 1652 (c242 s h eq) (add 1781 (c268 s h eq) (add 1655 (c245 s h eq) (add 1784 (c269 s h eq) (add 1787 (c270 s h eq) (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 827 (c344 s h eq) (add 803 (c790 s h eq) (add 1829 (c526 s h eq) (add 1583 (c681 s h eq) (add 1664 (c676 s h eq) (add 591 (c669 s h eq) (add 537 (c668 s h eq) (add 534 (c667 s h eq) (add 453 (c666 s h eq) (add 441 (c665 s h eq) (add 696 (c652 s h eq) (add 603 (c651 s h eq) (add 507 (c643 s h eq) (add 513 (c659 s h eq) (add 543 (c532 s h eq) (add 531 (c530 s h eq) (add 1745 (c524 s h eq) (add 417 (c522 s h eq) (add 1577 (c519 s h eq) (add 1748 (c407 s h eq) (add 1649 (c405 s h eq) (add 1643 (c404 s h eq) (add 1571 (c403 s h eq) (add 1559 (c402 s h eq) (add 1661 (c698 s h eq) (add 447 (c682 s h eq) (add 1667 (c8 s h) (add 699 (c0 s h) (add 0 (c677 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c842 : Cut (present s) (2^442 ||| 2^891 ||| 2^1648 ||| 2^1746) 0 := propagate (add 536 (c105 s h eq) (add 542 (c108 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 1793 (c272 s h eq) (add 1796 (c273 s h eq) (add 1670 (c246 s h eq) (add 1799 (c274 s h eq) (add 1673 (c247 s h eq) (add 1676 (c248 s h eq) (add 1679 (c249 s h eq) (add 1685 (c250 s h eq) (add 1688 (c251 s h eq) (add 2075 (c282 s h eq) (add 1691 (c252 s h eq) (add 1694 (c253 s h eq) (add 2081 (c283 s h eq) (add 1697 (c254 s h eq) (add 1700 (c255 s h eq) (add 1703 (c256 s h eq) (add 1832 (c275 s h eq) (add 1835 (c276 s h eq) (add 1580 (c220 s h eq) (add 2351 (c286 s h eq) (add 1838 (c277 s h eq) (add 1841 (c788 s h eq) (add 1844 (c278 s h eq) (add 1847 (c279 s h eq) (add 1595 (c223 s h eq) (add 1601 (c226 s h eq) (add 1604 (c229 s h eq) (add 1607 (c232 s h eq) (add 1739 (c259 s h eq) (add 1613 (c233 s h eq) (add 1616 (c234 s h eq) (add 2387 (c288 s h eq) (add 1619 (c235 s h eq) (add 1622 (c236 s h eq) (add 1751 (c262 s h eq) (add 1625 (c237 s h eq) (add 1628 (c238 s h eq) (add 1757 (c263 s h eq) (add 2435 (c290 s h eq) (add 1631 (c239 s h eq) (add 1760 (c264 s h eq) (add 2531 (c292 s h eq) (add 1763 (c265 s h eq) (add 1766 (c266 s h eq) (add 1769 (c267 s h eq) (add 1790 (c271 s h eq) (add 1652 (c242 s h eq) (add 1781 (c268 s h eq) (add 1655 (c245 s h eq) (add 1784 (c269 s h eq) (add 1787 (c270 s h eq) (add 509 (c718 s h eq) (add 696 (c652 s h eq) (add 603 (c651 s h eq) (add 507 (c643 s h eq) (add 513 (c659 s h eq) (add 543 (c532 s h eq) (add 531 (c530 s h eq) (add 1745 (c524 s h eq) (add 417 (c522 s h eq) (add 1577 (c519 s h eq) (add 545 (c509 s h eq) (add 539 (c508 s h eq) (add 557 (c422 s h eq) (add 1748 (c407 s h eq) (add 1649 (c405 s h eq) (add 1643 (c404 s h eq) (add 1571 (c403 s h eq) (add 1559 (c402 s h eq) (add 827 (c344 s h eq) (add 443 (c660 s h eq) (add 441 (c665 s h eq) (add 453 (c666 s h eq) (add 534 (c667 s h eq) (add 537 (c668 s h eq) (add 591 (c669 s h eq) (add 1664 (c676 s h eq) (add 1583 (c681 s h eq) (add 803 (c790 s h eq) (add 1829 (c526 s h eq) (add 533 (c841 s h eq) (add 449 (c2 s h) (add 447 (c414 s h eq) (add 699 (c0 s h) (add 1661 (c675 s h eq) (add 1667 (c677 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c843 : Cut (present s) (2^699 ||| 2^891 ||| 2^1648) (2^1745 ||| 2^1661 ||| 2^1583 ||| 2^1577) := propagate (add 1793 (c272 s h eq) (add 1796 (c273 s h eq) (add 1670 (c246 s h eq) (add 1799 (c274 s h eq) (add 1673 (c247 s h eq) (add 1676 (c248 s h eq) (add 1679 (c249 s h eq) (add 1685 (c250 s h eq) (add 1688 (c251 s h eq) (add 2075 (c282 s h eq) (add 1691 (c252 s h eq) (add 1694 (c253 s h eq) (add 2081 (c283 s h eq) (add 1697 (c254 s h eq) (add 1700 (c255 s h eq) (add 1703 (c256 s h eq) (add 1832 (c275 s h eq) (add 1835 (c276 s h eq) (add 1580 (c220 s h eq) (add 2351 (c286 s h eq) (add 1838 (c277 s h eq) (add 1841 (c788 s h eq) (add 1844 (c278 s h eq) (add 1847 (c279 s h eq) (add 1595 (c223 s h eq) (add 1601 (c226 s h eq) (add 1604 (c229 s h eq) (add 1607 (c232 s h eq) (add 1739 (c259 s h eq) (add 1613 (c233 s h eq) (add 1616 (c234 s h eq) (add 2387 (c288 s h eq) (add 1619 (c235 s h eq) (add 1622 (c236 s h eq) (add 1751 (c262 s h eq) (add 1625 (c237 s h eq) (add 1628 (c238 s h eq) (add 1757 (c263 s h eq) (add 2435 (c290 s h eq) (add 1631 (c239 s h eq) (add 1760 (c264 s h eq) (add 2531 (c292 s h eq) (add 1763 (c265 s h eq) (add 1766 (c266 s h eq) (add 1769 (c267 s h eq) (add 1790 (c271 s h eq) (add 1652 (c242 s h eq) (add 1781 (c268 s h eq) (add 1655 (c245 s h eq) (add 1784 (c269 s h eq) (add 1787 (c270 s h eq) (add 1748 (c407 s h eq) (add 1649 (c405 s h eq) (add 1643 (c404 s h eq) (add 1571 (c403 s h eq) (add 1559 (c402 s h eq) (add 1829 (c408 s h eq) (add 1667 (c677 s h eq) (add 1664 (c704 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c844 : Cut (present s) (2^447 ||| 2^532 ||| 2^1648) (2^533 ||| 2^509) := propagate (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 545 (c509 s h eq) (add 539 (c508 s h eq) (add 557 (c422 s h eq) (add 449 (c414 s h eq) (add 443 (c710 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c845 : Cut (present s) (2^453 ||| 2^1648) (2^533 ||| 2^509) := propagate (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 545 (c509 s h eq) (add 539 (c508 s h eq) (add 557 (c422 s h eq) (add 449 (c415 s h eq) (add 443 (c693 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c846 : Cut (present s) (2^534 ||| 2^1648) (2^533 ||| 2^509) := propagate (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 545 (c509 s h eq) (add 539 (c508 s h eq) (add 557 (c422 s h eq) (add 449 (c416 s h eq) (add 443 (c694 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c847 : Cut (present s) (2^441 ||| 2^532 ||| 2^1648) (2^533 ||| 2^509) := propagate (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 545 (c509 s h eq) (add 539 (c508 s h eq) (add 557 (c422 s h eq) (add 443 (c692 s h eq) (add 449 (c714 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c848 : Cut (present s) (2^1746) (2^801 ||| 2^448) := propagate (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 535 (c104 s h eq) (add 1306 (c214 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 1324 (c215 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 1648 (c836 s h eq) (add 545 (c509 s h eq) (add 539 (c508 s h eq) (add 544 (c441 s h eq) (add 538 (c440 s h eq) (add 557 (c422 s h eq) (add 813 (c478 s h eq) (add 1577 (c519 s h eq) (add 417 (c522 s h eq) (add 1745 (c524 s h eq) (add 531 (c530 s h eq) (add 543 (c532 s h eq) (add 513 (c659 s h eq) (add 897 (c731 s h eq) (add 825 (c840 s h eq) (add 891 (c3 s h) (add 507 (c643 s h eq) (add 603 (c651 s h eq) (add 696 (c652 s h eq) (add 509 (c718 s h eq) (add 508 (c722 s h eq) (add 442 (c842 s h eq) (add 532 (c1 s h) (add 537 (c590 s h eq) (add 533 (c705 s h eq) (add 1583 (c709 s h eq) (add 1661 (c713 s h eq) (add 699 (c843 s h eq) (add 447 (c844 s h eq) (add 453 (c845 s h eq) (add 534 (c846 s h eq) (add 441 (c847 s h eq) (add 591 (c0 s h) (add 449 (c418 s h eq) (add 443 (c695 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c849 : Cut (present s) (2^532 ||| 2^891 ||| 2^1648) (2^1746 ||| 2^699) := propagate (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 537 (c590 s h eq) (add 696 (c419 s h eq) (add 1641 (c461 s h eq) (add 1569 (c323 s h eq) (add 1557 (c303 s h eq) (add 417 (c637 s h eq) (add 507 (c643 s h eq) (add 513 (c644 s h eq) (add 543 (c650 s h eq) (add 603 (c651 s h eq) (add 509 (c720 s h eq) (add 1581 (c794 s h eq) (add 441 (c343 s h eq) (add 531 (c370 s h eq) (add 534 (c371 s h eq) (add 591 (c615 s h eq) (add 533 (c364 s h eq) (add 447 (c844 s h eq) (add 453 (c845 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c850 : Cut (present s) (2^509 ||| 2^532 ||| 2^1581) (2^1746 ||| 2^891 ||| 2^801) := propagate (add 1793 (c272 s h eq) (add 1796 (c273 s h eq) (add 1670 (c246 s h eq) (add 1799 (c274 s h eq) (add 1673 (c247 s h eq) (add 1676 (c248 s h eq) (add 1679 (c249 s h eq) (add 1685 (c250 s h eq) (add 1688 (c251 s h eq) (add 2075 (c282 s h eq) (add 1691 (c252 s h eq) (add 1694 (c253 s h eq) (add 2081 (c283 s h eq) (add 1697 (c254 s h eq) (add 1700 (c255 s h eq) (add 1703 (c256 s h eq) (add 1832 (c275 s h eq) (add 1835 (c276 s h eq) (add 1580 (c220 s h eq) (add 2351 (c286 s h eq) (add 1838 (c277 s h eq) (add 1841 (c788 s h eq) (add 1844 (c278 s h eq) (add 1847 (c279 s h eq) (add 1595 (c223 s h eq) (add 1601 (c226 s h eq) (add 1604 (c229 s h eq) (add 1607 (c232 s h eq) (add 1739 (c259 s h eq) (add 1613 (c233 s h eq) (add 1616 (c234 s h eq) (add 2387 (c288 s h eq) (add 1619 (c235 s h eq) (add 1622 (c236 s h eq) (add 1751 (c262 s h eq) (add 1625 (c237 s h eq) (add 1628 (c238 s h eq) (add 1757 (c263 s h eq) (add 2435 (c290 s h eq) (add 1631 (c239 s h eq) (add 1760 (c264 s h eq) (add 2531 (c292 s h eq) (add 1763 (c265 s h eq) (add 1766 (c266 s h eq) (add 1769 (c267 s h eq) (add 1790 (c271 s h eq) (add 1652 (c242 s h eq) (add 1781 (c268 s h eq) (add 1655 (c245 s h eq) (add 1784 (c269 s h eq) (add 1787 (c270 s h eq) (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 1648 (c836 s h eq) (add 1661 (c580 s h eq) (add 1583 (c577 s h eq) (add 1577 (c576 s h eq) (add 992 (c571 s h eq) (add 815 (c570 s h eq) (add 1641 (c461 s h eq) (add 1748 (c407 s h eq) (add 1649 (c405 s h eq) (add 1643 (c404 s h eq) (add 1571 (c403 s h eq) (add 1559 (c402 s h eq) (add 892 (c362 s h eq) (add 1664 (c340 s h eq) (add 1667 (c341 s h eq) (add 976 (c359 s h eq) (add 813 (c476 s h eq) (add 825 (c490 s h eq) (add 1745 (c406 s h eq) (add 1829 (c8 s h) (add 897 (c3 s h) (add 803 (c526 s h eq) (add 0 (c797 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c851 : Cut (present s) (2^509 ||| 2^532) (2^1746 ||| 2^891 ||| 2^801) := propagate (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 901 (c175 s h eq) (add 904 (c176 s h eq) (add 1033 (c202 s h eq) (add 907 (c177 s h eq) (add 1036 (c203 s h eq) (add 910 (c178 s h eq) (add 1039 (c204 s h eq) (add 1042 (c205 s h eq) (add 790 (c146 s h eq) (add 919 (c179 s h eq) (add 1306 (c214 s h eq) (add 922 (c180 s h eq) (add 1324 (c215 s h eq) (add 1063 (c206 s h eq) (add 937 (c181 s h eq) (add 1066 (c207 s h eq) (add 811 (c151 s h eq) (add 940 (c182 s h eq) (add 2350 (c285 s h eq) (add 943 (c183 s h eq) (add 946 (c184 s h eq) (add 1081 (c208 s h eq) (add 1084 (c209 s h eq) (add 1087 (c210 s h eq) (add 1090 (c211 s h eq) (add 2374 (c287 s h eq) (add 970 (c186 s h eq) (add 844 (c154 s h eq) (add 847 (c157 s h eq) (add 850 (c160 s h eq) (add 979 (c188 s h eq) (add 2518 (c291 s h eq) (add 853 (c162 s h eq) (add 982 (c189 s h eq) (add 856 (c163 s h eq) (add 859 (c164 s h eq) (add 988 (c191 s h eq) (add 862 (c165 s h eq) (add 2422 (c289 s h eq) (add 994 (c195 s h eq) (add 997 (c197 s h eq) (add 1000 (c198 s h eq) (add 874 (c167 s h eq) (add 880 (c169 s h eq) (add 883 (c170 s h eq) (add 1012 (c199 s h eq) (add 1018 (c201 s h eq) (add 886 (c171 s h eq) (add 1015 (c200 s h eq) (add 895 (c173 s h eq) (add 1648 (c836 s h eq) (add 1647 (c510 s h eq) (add 1641 (c461 s h eq) (add 898 (c447 s h eq) (add 814 (c444 s h eq) (add 808 (c443 s h eq) (add 802 (c442 s h eq) (add 892 (c362 s h eq) (add 1569 (c323 s h eq) (add 1557 (c303 s h eq) (add 1060 (c587 s h eq) (add 991 (c721 s h eq) (add 1581 (c850 s h eq) (add 1743 (c6 s h) (add 813 (c477 s h eq) (add 976 (c515 s h eq) (add 897 (c730 s h eq) (add 825 (c3 s h) (add 826 (c496 s h eq) (add 832 (c497 s h eq) (add 835 (c498 s h eq) (add 838 (c499 s h eq) (add 916 (c579 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c852 : Cut (present s) (2^825 ||| 2^1648) (2^533 ||| 2^509) := propagate (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 545 (c509 s h eq) (add 539 (c508 s h eq) (add 557 (c422 s h eq) (add 443 (c487 s h eq) (add 449 (c488 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c853 : Cut (present s) (2^813 ||| 2^1648) (2^1746) := propagate (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1647 (c510 s h eq) (add 1641 (c461 s h eq) (add 1569 (c323 s h eq) (add 1557 (c303 s h eq) (add 1581 (c476 s h eq) (add 1743 (c477 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c854 : Cut (present s) (2^532 ||| 2^897 ||| 2^1648) (2^1746) := propagate (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1793 (c272 s h eq) (add 1796 (c273 s h eq) (add 1670 (c246 s h eq) (add 1799 (c274 s h eq) (add 1673 (c247 s h eq) (add 1676 (c248 s h eq) (add 1679 (c249 s h eq) (add 1685 (c250 s h eq) (add 1688 (c251 s h eq) (add 2075 (c282 s h eq) (add 1691 (c252 s h eq) (add 1694 (c253 s h eq) (add 2081 (c283 s h eq) (add 1697 (c254 s h eq) (add 1700 (c255 s h eq) (add 1703 (c256 s h eq) (add 1832 (c275 s h eq) (add 1835 (c276 s h eq) (add 1580 (c220 s h eq) (add 2351 (c286 s h eq) (add 1838 (c277 s h eq) (add 1841 (c788 s h eq) (add 1844 (c278 s h eq) (add 1847 (c279 s h eq) (add 1595 (c223 s h eq) (add 1601 (c226 s h eq) (add 1604 (c229 s h eq) (add 1607 (c232 s h eq) (add 1739 (c259 s h eq) (add 1613 (c233 s h eq) (add 1616 (c234 s h eq) (add 2387 (c288 s h eq) (add 1619 (c235 s h eq) (add 1622 (c236 s h eq) (add 1751 (c262 s h eq) (add 1625 (c237 s h eq) (add 1628 (c238 s h eq) (add 1757 (c263 s h eq) (add 2435 (c290 s h eq) (add 1631 (c239 s h eq) (add 1760 (c264 s h eq) (add 2531 (c292 s h eq) (add 1763 (c265 s h eq) (add 1766 (c266 s h eq) (add 1769 (c267 s h eq) (add 1790 (c271 s h eq) (add 1652 (c242 s h eq) (add 1781 (c268 s h eq) (add 1655 (c245 s h eq) (add 1784 (c269 s h eq) (add 1787 (c270 s h eq) (add 992 (c571 s h eq) (add 815 (c570 s h eq) (add 1647 (c510 s h eq) (add 1641 (c461 s h eq) (add 1748 (c407 s h eq) (add 1649 (c405 s h eq) (add 1643 (c404 s h eq) (add 1571 (c403 s h eq) (add 1559 (c402 s h eq) (add 892 (c362 s h eq) (add 1569 (c323 s h eq) (add 1557 (c303 s h eq) (add 1743 (c730 s h eq) (add 1577 (c733 s h eq) (add 1581 (c6 s h) (add 1583 (c338 s h eq) (add 1661 (c339 s h eq) (add 1664 (c340 s h eq) (add 1667 (c341 s h eq) (add 976 (c359 s h eq) (add 1745 (c406 s h eq) (add 1829 (c8 s h) (add 803 (c797 s h eq) (add 0 (c526 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c855 : Cut (present s) (2^532) (2^1746 ||| 2^891 ||| 2^801) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1648 (c836 s h eq) (add 897 (c854 s h eq) (add 813 (c853 s h eq) (add 1647 (c510 s h eq) (add 1641 (c461 s h eq) (add 1569 (c323 s h eq) (add 1557 (c303 s h eq) (add 509 (c851 s h eq) (add 825 (c3 s h) (add 1581 (c490 s h eq) (add 417 (c500 s h eq) (add 441 (c501 s h eq) (add 513 (c608 s h eq) (add 543 (c611 s h eq) (add 603 (c612 s h eq) (add 533 (c852 s h eq) (add 1743 (c6 s h) (add 591 (c792 s h eq) (add 0 (c616 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c856 : Cut (present s) (2^532) (2^1746 ||| 2^801) := propagate (add 1648 (c836 s h eq) (add 1641 (c461 s h eq) (add 1569 (c323 s h eq) (add 1557 (c303 s h eq) (add 891 (c855 s h eq) (add 1581 (c794 s h eq) (add 699 (c849 s h eq) (add 1577 (c337 s h eq) (add 1583 (c338 s h eq) (add 1661 (c339 s h eq) (add 1745 (c406 s h eq) (add 0 (c843 s h eq) (nil (present s)))))))))))))) (by decide +kernel)
include s h eq in
private theorem c857 : Cut (present s) (2^891 ||| 2^1648) (2^1746 ||| 2^532 ||| 2^448) := propagate (add 535 (c104 s h eq) (add 1306 (c214 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 1324 (c215 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 1641 (c461 s h eq) (add 544 (c441 s h eq) (add 538 (c440 s h eq) (add 1569 (c323 s h eq) (add 1557 (c303 s h eq) (add 508 (c723 s h eq) (add 1581 (c794 s h eq) (add 442 (c1 s h) (add 0 (c325 s h eq) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c858 : Cut (present s) (2^1581) (2^801 ||| 2^448) := propagate (add 535 (c104 s h eq) (add 1306 (c214 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 1324 (c215 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 1648 (c836 s h eq) (add 1746 (c848 s h eq) (add 532 (c856 s h eq) (add 891 (c857 s h eq) (add 813 (c853 s h eq) (add 1641 (c461 s h eq) (add 544 (c441 s h eq) (add 538 (c440 s h eq) (add 892 (c362 s h eq) (add 442 (c325 s h eq) (add 815 (c328 s h eq) (add 992 (c329 s h eq) (add 976 (c359 s h eq) (add 825 (c490 s h eq) (add 508 (c1 s h) (add 897 (c3 s h) (add 803 (c734 s h eq) (add 0 (c797 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c859 : Cut (present s) 0 (2^801 ||| 2^448) := propagate (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 535 (c104 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 901 (c175 s h eq) (add 904 (c176 s h eq) (add 1033 (c202 s h eq) (add 907 (c177 s h eq) (add 1036 (c203 s h eq) (add 910 (c178 s h eq) (add 1039 (c204 s h eq) (add 1042 (c205 s h eq) (add 790 (c146 s h eq) (add 919 (c179 s h eq) (add 1306 (c214 s h eq) (add 922 (c180 s h eq) (add 1324 (c215 s h eq) (add 1063 (c206 s h eq) (add 937 (c181 s h eq) (add 1066 (c207 s h eq) (add 811 (c151 s h eq) (add 940 (c182 s h eq) (add 2350 (c285 s h eq) (add 943 (c183 s h eq) (add 946 (c184 s h eq) (add 1081 (c208 s h eq) (add 1084 (c209 s h eq) (add 1087 (c210 s h eq) (add 1090 (c211 s h eq) (add 2374 (c287 s h eq) (add 970 (c186 s h eq) (add 844 (c154 s h eq) (add 847 (c157 s h eq) (add 850 (c160 s h eq) (add 979 (c188 s h eq) (add 2518 (c291 s h eq) (add 853 (c162 s h eq) (add 982 (c189 s h eq) (add 856 (c163 s h eq) (add 859 (c164 s h eq) (add 988 (c191 s h eq) (add 862 (c165 s h eq) (add 2422 (c289 s h eq) (add 994 (c195 s h eq) (add 997 (c197 s h eq) (add 1000 (c198 s h eq) (add 874 (c167 s h eq) (add 880 (c169 s h eq) (add 883 (c170 s h eq) (add 1012 (c199 s h eq) (add 1018 (c201 s h eq) (add 886 (c171 s h eq) (add 1015 (c200 s h eq) (add 895 (c173 s h eq) (add 1648 (c836 s h eq) (add 1647 (c510 s h eq) (add 1641 (c461 s h eq) (add 898 (c447 s h eq) (add 814 (c444 s h eq) (add 808 (c443 s h eq) (add 802 (c442 s h eq) (add 544 (c441 s h eq) (add 538 (c440 s h eq) (add 892 (c362 s h eq) (add 1569 (c323 s h eq) (add 1557 (c303 s h eq) (add 1746 (c848 s h eq) (add 813 (c853 s h eq) (add 532 (c856 s h eq) (add 891 (c857 s h eq) (add 1581 (c858 s h eq) (add 1743 (c6 s h) (add 976 (c515 s h eq) (add 897 (c730 s h eq) (add 825 (c3 s h) (add 442 (c482 s h eq) (add 826 (c496 s h eq) (add 832 (c497 s h eq) (add 835 (c498 s h eq) (add 838 (c499 s h eq) (add 916 (c579 s h eq) (add 508 (c1 s h) (add 991 (c513 s h eq) (add 1060 (c514 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c860 : Cut (present s) 0 (2^1746 ||| 2^891 ||| 2^801) := propagate (add 1281 (c213 s h eq) (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 1233 (c212 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1793 (c272 s h eq) (add 1796 (c273 s h eq) (add 1670 (c246 s h eq) (add 1799 (c274 s h eq) (add 1673 (c247 s h eq) (add 1676 (c248 s h eq) (add 1679 (c249 s h eq) (add 1685 (c250 s h eq) (add 1688 (c251 s h eq) (add 2075 (c282 s h eq) (add 1691 (c252 s h eq) (add 1694 (c253 s h eq) (add 2081 (c283 s h eq) (add 1697 (c254 s h eq) (add 1700 (c255 s h eq) (add 1703 (c256 s h eq) (add 1832 (c275 s h eq) (add 1835 (c276 s h eq) (add 1580 (c220 s h eq) (add 2351 (c286 s h eq) (add 1838 (c277 s h eq) (add 1841 (c788 s h eq) (add 1844 (c278 s h eq) (add 1847 (c279 s h eq) (add 1595 (c223 s h eq) (add 1601 (c226 s h eq) (add 1604 (c229 s h eq) (add 1607 (c232 s h eq) (add 1739 (c259 s h eq) (add 1613 (c233 s h eq) (add 1616 (c234 s h eq) (add 2387 (c288 s h eq) (add 1619 (c235 s h eq) (add 1622 (c236 s h eq) (add 1751 (c262 s h eq) (add 1625 (c237 s h eq) (add 1628 (c238 s h eq) (add 1757 (c263 s h eq) (add 2435 (c290 s h eq) (add 1631 (c239 s h eq) (add 1760 (c264 s h eq) (add 2531 (c292 s h eq) (add 1763 (c265 s h eq) (add 1766 (c266 s h eq) (add 1769 (c267 s h eq) (add 1790 (c271 s h eq) (add 1652 (c242 s h eq) (add 1781 (c268 s h eq) (add 1655 (c245 s h eq) (add 1784 (c269 s h eq) (add 1787 (c270 s h eq) (add 1648 (c836 s h eq) (add 813 (c853 s h eq) (add 448 (c859 s h eq) (add 992 (c735 s h eq) (add 825 (c483 s h eq) (add 827 (c345 s h eq) (add 1647 (c510 s h eq) (add 1641 (c461 s h eq) (add 1748 (c407 s h eq) (add 1649 (c405 s h eq) (add 1643 (c404 s h eq) (add 1571 (c403 s h eq) (add 1559 (c402 s h eq) (add 1569 (c323 s h eq) (add 1557 (c303 s h eq) (add 899 (c814 s h eq) (add 897 (c3 s h) (add 815 (c725 s h eq) (add 893 (c726 s h eq) (add 1743 (c730 s h eq) (add 1577 (c733 s h eq) (add 803 (c5 s h) (add 1581 (c6 s h) (add 1829 (c526 s h eq) (add 1583 (c338 s h eq) (add 1661 (c339 s h eq) (add 1664 (c340 s h eq) (add 1667 (c341 s h eq) (add 1745 (c406 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c861 : Cut (present s) 0 (2^1746 ||| 2^801) := propagate (add 1793 (c272 s h eq) (add 1796 (c273 s h eq) (add 1670 (c246 s h eq) (add 1799 (c274 s h eq) (add 1673 (c247 s h eq) (add 1676 (c248 s h eq) (add 1679 (c249 s h eq) (add 1685 (c250 s h eq) (add 1688 (c251 s h eq) (add 2075 (c282 s h eq) (add 1691 (c252 s h eq) (add 1694 (c253 s h eq) (add 2081 (c283 s h eq) (add 1697 (c254 s h eq) (add 1700 (c255 s h eq) (add 1703 (c256 s h eq) (add 1832 (c275 s h eq) (add 1835 (c276 s h eq) (add 1580 (c220 s h eq) (add 2351 (c286 s h eq) (add 1838 (c277 s h eq) (add 1841 (c788 s h eq) (add 1844 (c278 s h eq) (add 1847 (c279 s h eq) (add 1595 (c223 s h eq) (add 1601 (c226 s h eq) (add 1604 (c229 s h eq) (add 1607 (c232 s h eq) (add 1739 (c259 s h eq) (add 1613 (c233 s h eq) (add 1616 (c234 s h eq) (add 2387 (c288 s h eq) (add 1619 (c235 s h eq) (add 1622 (c236 s h eq) (add 1751 (c262 s h eq) (add 1625 (c237 s h eq) (add 1628 (c238 s h eq) (add 1757 (c263 s h eq) (add 2435 (c290 s h eq) (add 1631 (c239 s h eq) (add 1760 (c264 s h eq) (add 2531 (c292 s h eq) (add 1763 (c265 s h eq) (add 1766 (c266 s h eq) (add 1769 (c267 s h eq) (add 1790 (c271 s h eq) (add 1652 (c242 s h eq) (add 1781 (c268 s h eq) (add 1655 (c245 s h eq) (add 1784 (c269 s h eq) (add 1787 (c270 s h eq) (add 448 (c859 s h eq) (add 827 (c345 s h eq) (add 1648 (c836 s h eq) (add 1641 (c461 s h eq) (add 1748 (c407 s h eq) (add 1649 (c405 s h eq) (add 1643 (c404 s h eq) (add 1571 (c403 s h eq) (add 1559 (c402 s h eq) (add 1569 (c323 s h eq) (add 1557 (c303 s h eq) (add 891 (c860 s h eq) (add 1581 (c794 s h eq) (add 803 (c790 s h eq) (add 1577 (c337 s h eq) (add 1583 (c338 s h eq) (add 1661 (c339 s h eq) (add 1664 (c340 s h eq) (add 1667 (c341 s h eq) (add 1745 (c406 s h eq) (add 1829 (c526 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c862 : Cut (present s) (2^441) (2^801) := propagate (add 873 (c166 s h eq) (add 894 (c172 s h eq) (add 990 (c193 s h eq) (add 987 (c190 s h eq) (add 849 (c159 s h eq) (add 993 (c194 s h eq) (add 846 (c156 s h eq) (add 843 (c153 s h eq) (add 969 (c185 s h eq) (add 1233 (c212 s h eq) (add 2349 (c284 s h eq) (add 810 (c150 s h eq) (add 807 (c148 s h eq) (add 789 (c145 s h eq) (add 1281 (c213 s h eq) (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 1746 (c861 s h eq) (add 813 (c478 s h eq) (add 448 (c859 s h eq) (add 825 (c483 s h eq) (add 897 (c731 s h eq) (add 891 (c3 s h) (add 509 (c718 s h eq) (add 449 (c373 s h eq) (add 1648 (c836 s h eq) (add 545 (c509 s h eq) (add 539 (c508 s h eq) (add 557 (c422 s h eq) (add 443 (c692 s h eq) (add 533 (c699 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c863 : Cut (present s) (2^1583) (2^801) := propagate (add 873 (c166 s h eq) (add 894 (c172 s h eq) (add 990 (c193 s h eq) (add 987 (c190 s h eq) (add 849 (c159 s h eq) (add 993 (c194 s h eq) (add 846 (c156 s h eq) (add 843 (c153 s h eq) (add 969 (c185 s h eq) (add 1233 (c212 s h eq) (add 2349 (c284 s h eq) (add 810 (c150 s h eq) (add 807 (c148 s h eq) (add 789 (c145 s h eq) (add 1281 (c213 s h eq) (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 1746 (c861 s h eq) (add 813 (c478 s h eq) (add 448 (c859 s h eq) (add 825 (c483 s h eq) (add 897 (c731 s h eq) (add 891 (c3 s h) (add 509 (c718 s h eq) (add 449 (c373 s h eq) (add 1648 (c836 s h eq) (add 545 (c509 s h eq) (add 539 (c508 s h eq) (add 557 (c422 s h eq) (add 533 (c520 s h eq) (add 443 (c691 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c864 : Cut (present s) 0 (2^801) := propagate (add 789 (c145 s h eq) (add 807 (c148 s h eq) (add 810 (c150 s h eq) (add 2349 (c284 s h eq) (add 969 (c185 s h eq) (add 843 (c153 s h eq) (add 846 (c156 s h eq) (add 993 (c194 s h eq) (add 849 (c159 s h eq) (add 987 (c190 s h eq) (add 990 (c193 s h eq) (add 894 (c172 s h eq) (add 873 (c166 s h eq) (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 1648 (c836 s h eq) (add 448 (c859 s h eq) (add 447 (c381 s h eq) (add 453 (c382 s h eq) (add 534 (c383 s h eq) (add 537 (c384 s h eq) (add 543 (c385 s h eq) (add 591 (c386 s h eq) (add 825 (c483 s h eq) (add 1746 (c861 s h eq) (add 813 (c478 s h eq) (add 1577 (c519 s h eq) (add 417 (c522 s h eq) (add 1745 (c524 s h eq) (add 531 (c530 s h eq) (add 513 (c659 s h eq) (add 897 (c731 s h eq) (add 891 (c3 s h) (add 507 (c643 s h eq) (add 603 (c651 s h eq) (add 696 (c652 s h eq) (add 441 (c862 s h eq) (add 699 (c0 s h) (add 1583 (c863 s h eq) (add 1661 (c675 s h eq) (add 0 (c843 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c865 : Cut (present s) (2^545) 0 := propagate (add 801 (c864 s h eq) (add 0 (c293 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c866 : Cut (present s) (2^1647) 0 := propagate (add 801 (c864 s h eq) (add 0 (c294 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c867 : Cut (present s) (2^1743) 0 := propagate (add 801 (c864 s h eq) (add 0 (c295 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c868 : Cut (present s) (2^1746) 0 := propagate (add 801 (c864 s h eq) (add 0 (c296 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c869 : Cut (present s) (2^1744) 0 := propagate (add 801 (c864 s h eq) (add 0 (c304 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c870 : Cut (present s) (2^991) 0 := propagate (add 801 (c864 s h eq) (add 0 (c360 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c871 : Cut (present s) (2^1558) 0 := propagate (add 801 (c864 s h eq) (add 1746 (c868 s h eq) (add 0 (c756 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c872 : Cut (present s) (2^443 ||| 2^803) (2^1557) := propagate (add 801 (c864 s h eq) (add 1647 (c866 s h eq) (add 1746 (c868 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1743 (c867 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1581 (c330 s h eq) (add 1569 (c312 s h eq) (add 1641 (c464 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c873 : Cut (present s) (2^443) (2^1648) := propagate (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 1558 (c871 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1747 (c805 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 1744 (c869 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 801 (c864 s h eq) (add 1647 (c866 s h eq) (add 1746 (c868 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1743 (c867 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1581 (c330 s h eq) (add 815 (c751 s h eq) (add 992 (c737 s h eq) (add 1582 (c687 s h eq) (add 899 (c431 s h eq) (add 827 (c347 s h eq) (add 1557 (c759 s h eq) (add 803 (c872 s h eq) (add 893 (c5 s h) (add 1570 (c757 s h eq) (add 1642 (c7 s h) (add 1641 (c460 s h eq) (add 1569 (c322 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c874 : Cut (present s) (2^443) 0 := propagate (add 1647 (c866 s h eq) (add 1746 (c868 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1743 (c867 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1581 (c330 s h eq) (add 1648 (c873 s h eq) (add 1557 (c303 s h eq) (add 1569 (c323 s h eq) (add 1641 (c461 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c875 : Cut (present s) (2^449 ||| 2^699 ||| 2^1648) 0 := propagate (add 1647 (c866 s h eq) (add 1746 (c868 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1743 (c867 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1793 (c272 s h eq) (add 1796 (c273 s h eq) (add 1670 (c246 s h eq) (add 1799 (c274 s h eq) (add 1673 (c247 s h eq) (add 1676 (c248 s h eq) (add 1679 (c249 s h eq) (add 1685 (c250 s h eq) (add 1688 (c251 s h eq) (add 2075 (c282 s h eq) (add 1691 (c252 s h eq) (add 1694 (c253 s h eq) (add 2081 (c283 s h eq) (add 1697 (c254 s h eq) (add 1700 (c255 s h eq) (add 1703 (c256 s h eq) (add 1832 (c275 s h eq) (add 1835 (c276 s h eq) (add 1580 (c220 s h eq) (add 2351 (c286 s h eq) (add 1838 (c277 s h eq) (add 1841 (c788 s h eq) (add 1844 (c278 s h eq) (add 1847 (c279 s h eq) (add 1595 (c223 s h eq) (add 1601 (c226 s h eq) (add 1604 (c229 s h eq) (add 1607 (c232 s h eq) (add 1739 (c259 s h eq) (add 1613 (c233 s h eq) (add 1616 (c234 s h eq) (add 2387 (c288 s h eq) (add 1619 (c235 s h eq) (add 1622 (c236 s h eq) (add 1751 (c262 s h eq) (add 1625 (c237 s h eq) (add 1628 (c238 s h eq) (add 1757 (c263 s h eq) (add 2435 (c290 s h eq) (add 1631 (c239 s h eq) (add 1760 (c264 s h eq) (add 2531 (c292 s h eq) (add 1763 (c265 s h eq) (add 1766 (c266 s h eq) (add 1769 (c267 s h eq) (add 1790 (c271 s h eq) (add 1652 (c242 s h eq) (add 1781 (c268 s h eq) (add 1655 (c245 s h eq) (add 1784 (c269 s h eq) (add 1787 (c270 s h eq) (add 1748 (c715 s h eq) (add 1583 (c413 s h eq) (add 1577 (c412 s h eq) (add 1829 (c408 s h eq) (add 1559 (c399 s h eq) (add 1557 (c303 s h eq) (add 1569 (c323 s h eq) (add 1571 (c403 s h eq) (add 1643 (c404 s h eq) (add 1649 (c405 s h eq) (add 1641 (c461 s h eq) (add 1581 (c6 s h) (add 1661 (c339 s h eq) (add 1664 (c340 s h eq) (add 1667 (c341 s h eq) (add 1745 (c406 s h eq) (add 0 (c8 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c876 : Cut (present s) (2^449 ||| 2^699 ||| 2^1581) 0 := propagate (add 1558 (c871 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 1747 (c805 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 1738 (c258 s h eq) (add 1744 (c869 s h eq) (add 1750 (c261 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 801 (c864 s h eq) (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 901 (c175 s h eq) (add 904 (c176 s h eq) (add 1033 (c202 s h eq) (add 907 (c177 s h eq) (add 1036 (c203 s h eq) (add 910 (c178 s h eq) (add 1039 (c204 s h eq) (add 1042 (c205 s h eq) (add 790 (c146 s h eq) (add 919 (c179 s h eq) (add 1306 (c214 s h eq) (add 922 (c180 s h eq) (add 1324 (c215 s h eq) (add 1063 (c206 s h eq) (add 937 (c181 s h eq) (add 1066 (c207 s h eq) (add 811 (c151 s h eq) (add 940 (c182 s h eq) (add 2350 (c285 s h eq) (add 943 (c183 s h eq) (add 946 (c184 s h eq) (add 1081 (c208 s h eq) (add 991 (c870 s h eq) (add 1084 (c209 s h eq) (add 1087 (c210 s h eq) (add 1090 (c211 s h eq) (add 2374 (c287 s h eq) (add 970 (c186 s h eq) (add 844 (c154 s h eq) (add 847 (c157 s h eq) (add 850 (c160 s h eq) (add 979 (c188 s h eq) (add 2518 (c291 s h eq) (add 853 (c162 s h eq) (add 982 (c189 s h eq) (add 856 (c163 s h eq) (add 859 (c164 s h eq) (add 988 (c191 s h eq) (add 862 (c165 s h eq) (add 2422 (c289 s h eq) (add 994 (c195 s h eq) (add 997 (c197 s h eq) (add 1000 (c198 s h eq) (add 874 (c167 s h eq) (add 880 (c169 s h eq) (add 883 (c170 s h eq) (add 1012 (c199 s h eq) (add 1018 (c201 s h eq) (add 886 (c171 s h eq) (add 1015 (c200 s h eq) (add 895 (c173 s h eq) (add 538 (c624 s h eq) (add 544 (c425 s h eq) (add 448 (c373 s h eq) (add 1582 (c777 s h eq) (add 1648 (c875 s h eq) (add 976 (c820 s h eq) (add 992 (c738 s h eq) (add 826 (c411 s h eq) (add 827 (c348 s h eq) (add 1060 (c398 s h eq) (add 916 (c397 s h eq) (add 835 (c394 s h eq) (add 832 (c393 s h eq) (add 815 (c328 s h eq) (add 1570 (c332 s h eq) (add 808 (c335 s h eq) (add 814 (c336 s h eq) (add 803 (c327 s h eq) (add 802 (c334 s h eq) (add 1642 (c7 s h) (add 899 (c435 s h eq) (add 838 (c400 s h eq) (add 893 (c5 s h) (add 892 (c395 s h eq) (add 898 (c396 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c877 : Cut (present s) (2^1642) (2^1581 ||| 2^1557 ||| 2^992 ||| 2^827 ||| 2^803) := propagate (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 1647 (c866 s h eq) (add 1746 (c868 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1743 (c867 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 801 (c864 s h eq) (add 815 (c751 s h eq) (add 899 (c435 s h eq) (add 1641 (c460 s h eq) (add 893 (c5 s h) (add 1569 (c6 s h) (add 0 (c322 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c878 : Cut (present s) 0 (2^1648 ||| 2^1582 ||| 2^1581 ||| 2^992 ||| 2^827 ||| 2^803) := propagate (add 1558 (c871 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1747 (c805 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 1744 (c869 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1746 (c868 s h eq) (add 801 (c864 s h eq) (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 815 (c751 s h eq) (add 1557 (c759 s h eq) (add 1642 (c877 s h eq) (add 1570 (c7 s h) (add 899 (c434 s h eq) (add 893 (c757 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c879 : Cut (present s) (2^449 ||| 2^699) 0 := propagate (add 801 (c864 s h eq) (add 1647 (c866 s h eq) (add 1746 (c868 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1743 (c867 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1558 (c871 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1747 (c805 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 1744 (c869 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 827 (c348 s h eq) (add 448 (c373 s h eq) (add 544 (c425 s h eq) (add 538 (c624 s h eq) (add 992 (c738 s h eq) (add 1582 (c777 s h eq) (add 1648 (c875 s h eq) (add 1557 (c759 s h eq) (add 1581 (c876 s h eq) (add 803 (c878 s h eq) (add 1569 (c312 s h eq) (add 1570 (c465 s h eq) (add 1641 (c6 s h) (add 1642 (c7 s h) (add 0 (c460 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c880 : Cut (present s) (2^539) (2^508) := propagate (add 1747 (c805 s h eq) (add 1558 (c871 s h eq) (add 535 (c104 s h eq) (add 1306 (c214 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 1324 (c215 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 801 (c864 s h eq) (add 532 (c365 s h eq) (add 448 (c374 s h eq) (add 1648 (c508 s h eq) (add 538 (c626 s h eq) (add 442 (c661 s h eq) (add 1557 (c759 s h eq) (add 544 (c1 s h) (add 0 (c761 s h eq) (nil (present s)))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c881 : Cut (present s) (2^557) (2^1582) := propagate (add 1558 (c871 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1747 (c805 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 1744 (c869 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 801 (c864 s h eq) (add 992 (c741 s h eq) (add 1648 (c422 s h eq) (add 1642 (c421 s h eq) (add 827 (c367 s h eq) (add 1570 (c7 s h) (add 1581 (c332 s h eq) (add 803 (c465 s h eq) (add 0 (c878 s h eq) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c882 : Cut (present s) (2^557) 0 := propagate (add 448 (c376 s h eq) (add 544 (c429 s h eq) (add 1582 (c881 s h eq) (add 538 (c629 s h eq) (add 0 (c777 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c883 : Cut (present s) (2^442 ||| 2^533) (2^1648) := propagate (add 1558 (c871 s h eq) (add 1747 (c805 s h eq) (add 801 (c864 s h eq) (add 1647 (c866 s h eq) (add 1746 (c868 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1743 (c867 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1557 (c759 s h eq) (add 992 (c512 s h eq) (add 1582 (c389 s h eq) (add 1581 (c325 s h eq) (add 827 (c344 s h eq) (add 803 (c878 s h eq) (add 1569 (c312 s h eq) (add 1641 (c463 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c884 : Cut (present s) (2^533) (2^1648 ||| 2^1581 ||| 2^827) := propagate (add 801 (c864 s h eq) (add 1647 (c866 s h eq) (add 1746 (c868 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1743 (c867 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1558 (c871 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1747 (c805 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 1744 (c869 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1557 (c759 s h eq) (add 992 (c512 s h eq) (add 1582 (c389 s h eq) (add 803 (c878 s h eq) (add 1569 (c312 s h eq) (add 1570 (c465 s h eq) (add 1641 (c6 s h) (add 1642 (c7 s h) (add 0 (c460 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c885 : Cut (present s) (2^699) (2^1648) := propagate (add 557 (c882 s h eq) (add 497 (c98 s h eq) (add 491 (c95 s h eq) (add 629 (c123 s h eq) (add 722 (c139 s h eq) (add 461 (c88 s h eq) (add 725 (c142 s h eq) (add 545 (c865 s h eq) (add 554 (c113 s h eq) (add 677 (c132 s h eq) (add 443 (c874 s h eq) (add 2081 (c283 s h eq) (add 542 (c108 s h eq) (add 2075 (c282 s h eq) (add 536 (c105 s h eq) (add 535 (c104 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 1558 (c871 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 1747 (c805 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 1738 (c258 s h eq) (add 1744 (c869 s h eq) (add 1750 (c261 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 801 (c864 s h eq) (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 901 (c175 s h eq) (add 904 (c176 s h eq) (add 1033 (c202 s h eq) (add 907 (c177 s h eq) (add 1036 (c203 s h eq) (add 910 (c178 s h eq) (add 1039 (c204 s h eq) (add 1042 (c205 s h eq) (add 790 (c146 s h eq) (add 919 (c179 s h eq) (add 1306 (c214 s h eq) (add 922 (c180 s h eq) (add 1324 (c215 s h eq) (add 1063 (c206 s h eq) (add 937 (c181 s h eq) (add 1066 (c207 s h eq) (add 811 (c151 s h eq) (add 940 (c182 s h eq) (add 2350 (c285 s h eq) (add 943 (c183 s h eq) (add 946 (c184 s h eq) (add 1081 (c208 s h eq) (add 991 (c870 s h eq) (add 1084 (c209 s h eq) (add 1087 (c210 s h eq) (add 1090 (c211 s h eq) (add 2374 (c287 s h eq) (add 970 (c186 s h eq) (add 844 (c154 s h eq) (add 847 (c157 s h eq) (add 850 (c160 s h eq) (add 979 (c188 s h eq) (add 2518 (c291 s h eq) (add 853 (c162 s h eq) (add 982 (c189 s h eq) (add 856 (c163 s h eq) (add 859 (c164 s h eq) (add 988 (c191 s h eq) (add 862 (c165 s h eq) (add 2422 (c289 s h eq) (add 994 (c195 s h eq) (add 997 (c197 s h eq) (add 1000 (c198 s h eq) (add 874 (c167 s h eq) (add 880 (c169 s h eq) (add 883 (c170 s h eq) (add 1012 (c199 s h eq) (add 1018 (c201 s h eq) (add 886 (c171 s h eq) (add 1015 (c200 s h eq) (add 895 (c173 s h eq) (add 508 (c534 s h eq) (add 539 (c880 s h eq) (add 509 (c591 s h eq) (add 449 (c879 s h eq) (add 533 (c2 s h) (add 532 (c613 s h eq) (add 544 (c427 s h eq) (add 538 (c625 s h eq) (add 992 (c512 s h eq) (add 815 (c511 s h eq) (add 1582 (c389 s h eq) (add 1060 (c398 s h eq) (add 916 (c397 s h eq) (add 835 (c394 s h eq) (add 832 (c393 s h eq) (add 976 (c820 s h eq) (add 442 (c883 s h eq) (add 448 (c1 s h) (add 827 (c345 s h eq) (add 808 (c378 s h eq) (add 814 (c379 s h eq) (add 826 (c380 s h eq) (add 1581 (c884 s h eq) (add 1570 (c332 s h eq) (add 803 (c327 s h eq) (add 802 (c334 s h eq) (add 1642 (c7 s h) (add 899 (c435 s h eq) (add 838 (c400 s h eq) (add 893 (c5 s h) (add 892 (c395 s h eq) (add 898 (c396 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c886 : Cut (present s) (2^699) 0 := propagate (add 536 (c105 s h eq) (add 542 (c108 s h eq) (add 443 (c874 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 545 (c865 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 557 (c882 s h eq) (add 1647 (c866 s h eq) (add 1746 (c868 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1743 (c867 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1793 (c272 s h eq) (add 1796 (c273 s h eq) (add 1670 (c246 s h eq) (add 1799 (c274 s h eq) (add 1673 (c247 s h eq) (add 1676 (c248 s h eq) (add 1679 (c249 s h eq) (add 1685 (c250 s h eq) (add 1688 (c251 s h eq) (add 2075 (c282 s h eq) (add 1691 (c252 s h eq) (add 1694 (c253 s h eq) (add 2081 (c283 s h eq) (add 1697 (c254 s h eq) (add 1700 (c255 s h eq) (add 1703 (c256 s h eq) (add 1832 (c275 s h eq) (add 1835 (c276 s h eq) (add 1580 (c220 s h eq) (add 2351 (c286 s h eq) (add 1838 (c277 s h eq) (add 1841 (c788 s h eq) (add 1844 (c278 s h eq) (add 1847 (c279 s h eq) (add 1595 (c223 s h eq) (add 1601 (c226 s h eq) (add 1604 (c229 s h eq) (add 1607 (c232 s h eq) (add 1739 (c259 s h eq) (add 1613 (c233 s h eq) (add 1616 (c234 s h eq) (add 2387 (c288 s h eq) (add 1619 (c235 s h eq) (add 1622 (c236 s h eq) (add 1751 (c262 s h eq) (add 1625 (c237 s h eq) (add 1628 (c238 s h eq) (add 1757 (c263 s h eq) (add 2435 (c290 s h eq) (add 1631 (c239 s h eq) (add 1760 (c264 s h eq) (add 2531 (c292 s h eq) (add 1763 (c265 s h eq) (add 1766 (c266 s h eq) (add 1769 (c267 s h eq) (add 1790 (c271 s h eq) (add 1652 (c242 s h eq) (add 1781 (c268 s h eq) (add 1655 (c245 s h eq) (add 1784 (c269 s h eq) (add 1787 (c270 s h eq) (add 1559 (c399 s h eq) (add 1829 (c408 s h eq) (add 508 (c534 s h eq) (add 509 (c591 s h eq) (add 449 (c879 s h eq) (add 539 (c880 s h eq) (add 533 (c2 s h) (add 1577 (c390 s h eq) (add 1648 (c885 s h eq) (add 1557 (c303 s h eq) (add 1569 (c323 s h eq) (add 1571 (c403 s h eq) (add 1643 (c404 s h eq) (add 1649 (c405 s h eq) (add 1748 (c407 s h eq) (add 1641 (c461 s h eq) (add 1581 (c6 s h) (add 1583 (c338 s h eq) (add 1661 (c339 s h eq) (add 1664 (c340 s h eq) (add 1667 (c341 s h eq) (add 1745 (c406 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c887 : Cut (present s) (2^448 ||| 2^1648) 0 := propagate (add 1787 (c270 s h eq) (add 1784 (c269 s h eq) (add 1655 (c245 s h eq) (add 1781 (c268 s h eq) (add 1652 (c242 s h eq) (add 1790 (c271 s h eq) (add 1769 (c267 s h eq) (add 1766 (c266 s h eq) (add 1763 (c265 s h eq) (add 1760 (c264 s h eq) (add 1631 (c239 s h eq) (add 1757 (c263 s h eq) (add 1628 (c238 s h eq) (add 1625 (c237 s h eq) (add 1751 (c262 s h eq) (add 1622 (c236 s h eq) (add 1619 (c235 s h eq) (add 1616 (c234 s h eq) (add 1613 (c233 s h eq) (add 1739 (c259 s h eq) (add 1607 (c232 s h eq) (add 1604 (c229 s h eq) (add 1601 (c226 s h eq) (add 1595 (c223 s h eq) (add 1847 (c279 s h eq) (add 1844 (c278 s h eq) (add 1841 (c788 s h eq) (add 1838 (c277 s h eq) (add 1580 (c220 s h eq) (add 1835 (c276 s h eq) (add 1832 (c275 s h eq) (add 1703 (c256 s h eq) (add 1700 (c255 s h eq) (add 1697 (c254 s h eq) (add 2081 (c283 s h eq) (add 1694 (c253 s h eq) (add 1691 (c252 s h eq) (add 2075 (c282 s h eq) (add 1688 (c251 s h eq) (add 1685 (c250 s h eq) (add 1679 (c249 s h eq) (add 1676 (c248 s h eq) (add 1673 (c247 s h eq) (add 1799 (c274 s h eq) (add 1670 (c246 s h eq) (add 1796 (c273 s h eq) (add 1650 (c240 s h eq) (add 1653 (c243 s h eq) (add 1749 (c260 s h eq) (add 1743 (c867 s h eq) (add 1737 (c257 s h eq) (add 1605 (c230 s h eq) (add 1602 (c227 s h eq) (add 1599 (c224 s h eq) (add 1593 (c221 s h eq) (add 2349 (c284 s h eq) (add 1578 (c218 s h eq) (add 1575 (c216 s h eq) (add 1746 (c868 s h eq) (add 1647 (c866 s h eq) (add 1793 (c272 s h eq) (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 801 (c864 s h eq) (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 699 (c886 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 1559 (c402 s h eq) (add 1557 (c303 s h eq) (add 1569 (c323 s h eq) (add 1641 (c461 s h eq) (add 1581 (c6 s h) (add 1583 (c338 s h eq) (add 1748 (c407 s h eq) (add 1649 (c405 s h eq) (add 1643 (c404 s h eq) (add 1571 (c403 s h eq) (add 1577 (c337 s h eq) (add 1661 (c339 s h eq) (add 1664 (c340 s h eq) (add 1667 (c341 s h eq) (add 1745 (c406 s h eq) (add 1829 (c8 s h) (add 899 (c451 s h eq) (add 803 (c327 s h eq) (add 417 (c342 s h eq) (add 513 (c649 s h eq) (add 591 (c615 s h eq) (add 537 (c372 s h eq) (add 534 (c371 s h eq) (add 531 (c370 s h eq) (add 441 (c343 s h eq) (add 992 (c329 s h eq) (add 815 (c328 s h eq) (add 827 (c345 s h eq) (add 447 (c381 s h eq) (add 453 (c382 s h eq) (add 543 (c385 s h eq) (add 893 (c5 s h) (add 603 (c387 s h eq) (add 696 (c388 s h eq) (add 507 (c368 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c888 : Cut (present s) (2^893 ||| 2^1648) 0 := propagate (add 1650 (c240 s h eq) (add 1653 (c243 s h eq) (add 1749 (c260 s h eq) (add 1743 (c867 s h eq) (add 1737 (c257 s h eq) (add 1605 (c230 s h eq) (add 1602 (c227 s h eq) (add 1599 (c224 s h eq) (add 1593 (c221 s h eq) (add 2349 (c284 s h eq) (add 1578 (c218 s h eq) (add 1575 (c216 s h eq) (add 1746 (c868 s h eq) (add 1647 (c866 s h eq) (add 801 (c864 s h eq) (add 535 (c104 s h eq) (add 1306 (c214 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 1324 (c215 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 557 (c882 s h eq) (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 443 (c874 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 545 (c865 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 699 (c886 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 448 (c887 s h eq) (add 1557 (c303 s h eq) (add 1569 (c323 s h eq) (add 1641 (c461 s h eq) (add 1581 (c6 s h) (add 417 (c342 s h eq) (add 513 (c649 s h eq) (add 591 (c615 s h eq) (add 537 (c372 s h eq) (add 534 (c371 s h eq) (add 531 (c370 s h eq) (add 441 (c343 s h eq) (add 442 (c325 s h eq) (add 539 (c508 s h eq) (add 544 (c441 s h eq) (add 538 (c440 s h eq) (add 509 (c321 s h eq) (add 603 (c387 s h eq) (add 696 (c388 s h eq) (add 508 (c320 s h eq) (add 507 (c368 s h eq) (add 532 (c1 s h) (add 533 (c364 s h eq) (add 447 (c844 s h eq) (add 449 (c2 s h) (add 453 (c845 s h eq) (add 543 (c0 s h) (add 0 (c417 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c889 : Cut (present s) (2^1648) 0 := propagate (add 1647 (c866 s h eq) (add 1746 (c868 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1743 (c867 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 801 (c864 s h eq) (add 1793 (c272 s h eq) (add 1796 (c273 s h eq) (add 1670 (c246 s h eq) (add 1799 (c274 s h eq) (add 1673 (c247 s h eq) (add 1676 (c248 s h eq) (add 1679 (c249 s h eq) (add 1685 (c250 s h eq) (add 1688 (c251 s h eq) (add 2075 (c282 s h eq) (add 1691 (c252 s h eq) (add 1694 (c253 s h eq) (add 2081 (c283 s h eq) (add 1697 (c254 s h eq) (add 1700 (c255 s h eq) (add 1703 (c256 s h eq) (add 1832 (c275 s h eq) (add 1835 (c276 s h eq) (add 1580 (c220 s h eq) (add 1838 (c277 s h eq) (add 1841 (c788 s h eq) (add 1844 (c278 s h eq) (add 1847 (c279 s h eq) (add 1595 (c223 s h eq) (add 1601 (c226 s h eq) (add 1604 (c229 s h eq) (add 1607 (c232 s h eq) (add 1739 (c259 s h eq) (add 1613 (c233 s h eq) (add 1616 (c234 s h eq) (add 1619 (c235 s h eq) (add 1622 (c236 s h eq) (add 1751 (c262 s h eq) (add 1625 (c237 s h eq) (add 1628 (c238 s h eq) (add 1757 (c263 s h eq) (add 1631 (c239 s h eq) (add 1760 (c264 s h eq) (add 1763 (c265 s h eq) (add 1766 (c266 s h eq) (add 1769 (c267 s h eq) (add 1790 (c271 s h eq) (add 1652 (c242 s h eq) (add 1781 (c268 s h eq) (add 1655 (c245 s h eq) (add 1784 (c269 s h eq) (add 1787 (c270 s h eq) (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 901 (c175 s h eq) (add 904 (c176 s h eq) (add 1033 (c202 s h eq) (add 907 (c177 s h eq) (add 1036 (c203 s h eq) (add 910 (c178 s h eq) (add 1039 (c204 s h eq) (add 1042 (c205 s h eq) (add 790 (c146 s h eq) (add 919 (c179 s h eq) (add 1306 (c214 s h eq) (add 922 (c180 s h eq) (add 1324 (c215 s h eq) (add 1063 (c206 s h eq) (add 937 (c181 s h eq) (add 1066 (c207 s h eq) (add 811 (c151 s h eq) (add 940 (c182 s h eq) (add 2350 (c285 s h eq) (add 943 (c183 s h eq) (add 946 (c184 s h eq) (add 1081 (c208 s h eq) (add 991 (c870 s h eq) (add 1084 (c209 s h eq) (add 1087 (c210 s h eq) (add 1090 (c211 s h eq) (add 2374 (c287 s h eq) (add 970 (c186 s h eq) (add 844 (c154 s h eq) (add 847 (c157 s h eq) (add 850 (c160 s h eq) (add 979 (c188 s h eq) (add 2518 (c291 s h eq) (add 853 (c162 s h eq) (add 982 (c189 s h eq) (add 856 (c163 s h eq) (add 859 (c164 s h eq) (add 988 (c191 s h eq) (add 862 (c165 s h eq) (add 2422 (c289 s h eq) (add 994 (c195 s h eq) (add 997 (c197 s h eq) (add 1000 (c198 s h eq) (add 874 (c167 s h eq) (add 880 (c169 s h eq) (add 883 (c170 s h eq) (add 1012 (c199 s h eq) (add 1018 (c201 s h eq) (add 886 (c171 s h eq) (add 1015 (c200 s h eq) (add 895 (c173 s h eq) (add 1557 (c303 s h eq) (add 1569 (c323 s h eq) (add 892 (c362 s h eq) (add 1559 (c402 s h eq) (add 1571 (c403 s h eq) (add 1643 (c404 s h eq) (add 1649 (c405 s h eq) (add 1748 (c407 s h eq) (add 802 (c442 s h eq) (add 808 (c443 s h eq) (add 814 (c444 s h eq) (add 898 (c447 s h eq) (add 1641 (c461 s h eq) (add 1581 (c6 s h) (add 815 (c328 s h eq) (add 992 (c329 s h eq) (add 1577 (c337 s h eq) (add 1583 (c338 s h eq) (add 1661 (c339 s h eq) (add 1664 (c340 s h eq) (add 1667 (c341 s h eq) (add 976 (c359 s h eq) (add 1060 (c361 s h eq) (add 803 (c327 s h eq) (add 1745 (c406 s h eq) (add 1829 (c8 s h) (add 899 (c451 s h eq) (add 893 (c888 s h eq) (add 827 (c5 s h) (add 826 (c354 s h eq) (add 832 (c355 s h eq) (add 835 (c356 s h eq) (add 838 (c357 s h eq) (add 916 (c358 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c890 : Cut (present s) (2^1557) 0 := propagate (add 1648 (c889 s h eq) (add 801 (c864 s h eq) (add 1558 (c871 s h eq) (add 1747 (c805 s h eq) (add 0 (c759 s h eq) (nil (present s))))))) (by decide +kernel)
include s h eq in
private theorem c891 : Cut (present s) (2^544) 0 := propagate (add 1557 (c890 s h eq) (add 801 (c864 s h eq) (add 0 (c761 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c892 : Cut (present s) (2^827) (2^448) := propagate (add 1746 (c868 s h eq) (add 1648 (c889 s h eq) (add 1744 (c869 s h eq) (add 1558 (c871 s h eq) (add 544 (c891 s h eq) (add 1570 (c350 s h eq) (add 538 (c758 s h eq) (add 1582 (c800 s h eq) (add 0 (c777 s h eq) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c893 : Cut (present s) (2^1642) (2^992 ||| 2^803 ||| 2^538 ||| 2^448) := propagate (add 1648 (c889 s h eq) (add 544 (c891 s h eq) (add 535 (c104 s h eq) (add 1306 (c214 s h eq) (add 541 (c107 s h eq) (add 676 (c131 s h eq) (add 553 (c112 s h eq) (add 1324 (c215 s h eq) (add 556 (c115 s h eq) (add 724 (c141 s h eq) (add 460 (c87 s h eq) (add 721 (c138 s h eq) (add 628 (c122 s h eq) (add 490 (c94 s h eq) (add 496 (c97 s h eq) (add 896 (c174 s h eq) (add 791 (c147 s h eq) (add 809 (c149 s h eq) (add 812 (c152 s h eq) (add 2351 (c286 s h eq) (add 971 (c187 s h eq) (add 845 (c155 s h eq) (add 848 (c158 s h eq) (add 2387 (c288 s h eq) (add 851 (c161 s h eq) (add 989 (c192 s h eq) (add 2435 (c290 s h eq) (add 2531 (c292 s h eq) (add 995 (c196 s h eq) (add 875 (c168 s h eq) (add 801 (c864 s h eq) (add 557 (c882 s h eq) (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 443 (c874 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 545 (c865 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 516 (c102 s h eq) (add 519 (c103 s h eq) (add 648 (c128 s h eq) (add 651 (c129 s h eq) (add 405 (c83 s h eq) (add 540 (c106 s h eq) (add 546 (c109 s h eq) (add 675 (c130 s h eq) (add 549 (c110 s h eq) (add 678 (c133 s h eq) (add 423 (c84 s h eq) (add 552 (c111 s h eq) (add 681 (c134 s h eq) (add 555 (c114 s h eq) (add 684 (c135 s h eq) (add 558 (c116 s h eq) (add 687 (c136 s h eq) (add 1281 (c213 s h eq) (add 561 (c117 s h eq) (add 564 (c118 s h eq) (add 567 (c119 s h eq) (add 699 (c886 s h eq) (add 450 (c85 s h eq) (add 1989 (c280 s h eq) (add 585 (c120 s h eq) (add 459 (c86 s h eq) (add 1233 (c212 s h eq) (add 462 (c89 s h eq) (add 720 (c137 s h eq) (add 465 (c90 s h eq) (add 723 (c140 s h eq) (add 468 (c91 s h eq) (add 726 (c143 s h eq) (add 471 (c92 s h eq) (add 729 (c144 s h eq) (add 2037 (c281 s h eq) (add 489 (c93 s h eq) (add 495 (c96 s h eq) (add 498 (c99 s h eq) (add 627 (c121 s h eq) (add 639 (c127 s h eq) (add 501 (c100 s h eq) (add 630 (c124 s h eq) (add 633 (c125 s h eq) (add 636 (c126 s h eq) (add 510 (c101 s h eq) (add 508 (c505 s h eq) (add 539 (c880 s h eq) (add 591 (c617 s h eq) (add 509 (c575 s h eq) (add 899 (c435 s h eq) (add 1582 (c777 s h eq) (add 827 (c892 s h eq) (add 1581 (c878 s h eq) (add 442 (c325 s h eq) (add 815 (c328 s h eq) (add 441 (c343 s h eq) (add 531 (c370 s h eq) (add 534 (c371 s h eq) (add 537 (c372 s h eq) (add 513 (c649 s h eq) (add 417 (c342 s h eq) (add 532 (c1 s h) (add 893 (c5 s h) (add 696 (c419 s h eq) (add 533 (c364 s h eq) (add 603 (c387 s h eq) (add 507 (c368 s h eq) (add 449 (c2 s h) (add 447 (c414 s h eq) (add 453 (c415 s h eq) (add 543 (c417 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c894 : Cut (present s) (2^1642) (2^803 ||| 2^538 ||| 2^448) := propagate (add 1647 (c866 s h eq) (add 1746 (c868 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1557 (c890 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1743 (c867 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1641 (c460 s h eq) (add 992 (c893 s h eq) (add 1569 (c316 s h eq) (add 1581 (c329 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c895 : Cut (present s) 0 (2^803 ||| 2^538 ||| 2^448) := propagate (add 544 (c891 s h eq) (add 1558 (c871 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1747 (c805 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 1744 (c869 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1648 (c889 s h eq) (add 1647 (c866 s h eq) (add 1746 (c868 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1557 (c890 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1743 (c867 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 827 (c892 s h eq) (add 1582 (c777 s h eq) (add 1642 (c894 s h eq) (add 1570 (c7 s h) (add 1569 (c318 s h eq) (add 1581 (c332 s h eq) (add 992 (c878 s h eq) (add 1641 (c6 s h) (add 0 (c457 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c896 : Cut (present s) 0 (2^803 ||| 2^448) := propagate (add 1648 (c889 s h eq) (add 557 (c882 s h eq) (add 536 (c105 s h eq) (add 2075 (c282 s h eq) (add 542 (c108 s h eq) (add 2081 (c283 s h eq) (add 443 (c874 s h eq) (add 677 (c132 s h eq) (add 554 (c113 s h eq) (add 545 (c865 s h eq) (add 725 (c142 s h eq) (add 461 (c88 s h eq) (add 722 (c139 s h eq) (add 629 (c123 s h eq) (add 491 (c95 s h eq) (add 497 (c98 s h eq) (add 827 (c892 s h eq) (add 538 (c895 s h eq) (add 1581 (c326 s h eq) (add 449 (c624 s h eq) (add 533 (c625 s h eq) (add 539 (c626 s h eq) (add 1582 (c629 s h eq) (add 992 (c878 s h eq) (add 509 (c2 s h) (add 0 (c574 s h eq) (nil (present s)))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c897 : Cut (present s) (2^803) 0 := propagate (add 801 (c864 s h eq) (add 1647 (c866 s h eq) (add 1746 (c868 s h eq) (add 1575 (c216 s h eq) (add 1578 (c218 s h eq) (add 2349 (c284 s h eq) (add 1557 (c890 s h eq) (add 1593 (c221 s h eq) (add 1599 (c224 s h eq) (add 1602 (c227 s h eq) (add 1605 (c230 s h eq) (add 1989 (c280 s h eq) (add 1737 (c257 s h eq) (add 1743 (c867 s h eq) (add 1749 (c260 s h eq) (add 2037 (c281 s h eq) (add 1653 (c243 s h eq) (add 1650 (c240 s h eq) (add 1558 (c871 s h eq) (add 1576 (c217 s h eq) (add 1579 (c219 s h eq) (add 2350 (c285 s h eq) (add 1747 (c805 s h eq) (add 1594 (c222 s h eq) (add 1600 (c225 s h eq) (add 1603 (c228 s h eq) (add 1606 (c231 s h eq) (add 2374 (c287 s h eq) (add 1738 (c258 s h eq) (add 1744 (c869 s h eq) (add 1648 (c889 s h eq) (add 2518 (c291 s h eq) (add 1750 (c261 s h eq) (add 2422 (c289 s h eq) (add 1654 (c244 s h eq) (add 1651 (c241 s h eq) (add 1569 (c312 s h eq) (add 1581 (c327 s h eq) (add 1570 (c465 s h eq) (add 1641 (c6 s h) (add 1582 (c459 s h eq) (add 1642 (c460 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c898 : Cut (present s) 0 (2^448) := propagate (add 803 (c897 s h eq) (add 0 (c896 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c899 : Cut (present s) (2^827) 0 := propagate (add 448 (c898 s h eq) (add 0 (c345 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c900 : Cut (present s) (2^1582) 0 := propagate (add 448 (c898 s h eq) (add 0 (c377 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c901 : Cut (present s) (2^447) 0 := propagate (add 448 (c898 s h eq) (add 0 (c381 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c902 : Cut (present s) (2^453) 0 := propagate (add 448 (c898 s h eq) (add 0 (c382 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c903 : Cut (present s) (2^534) 0 := propagate (add 448 (c898 s h eq) (add 0 (c383 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c904 : Cut (present s) (2^537) 0 := propagate (add 448 (c898 s h eq) (add 0 (c384 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c905 : Cut (present s) (2^543) 0 := propagate (add 448 (c898 s h eq) (add 0 (c385 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c906 : Cut (present s) (2^591) 0 := propagate (add 448 (c898 s h eq) (add 0 (c386 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c907 : Cut (present s) (2^992) 0 := propagate (add 448 (c898 s h eq) (add 0 (c735 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c908 : Cut (present s) 0 (2^1581) := propagate (add 992 (c907 s h eq) (add 1648 (c889 s h eq) (add 803 (c897 s h eq) (add 1582 (c900 s h eq) (add 827 (c899 s h eq) (add 0 (c878 s h eq) (nil (present s)))))))) (by decide +kernel)
include s h eq in
private theorem c909 : Cut (present s) (2^815) 0 := propagate (add 1581 (c908 s h eq) (add 0 (c328 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c910 : Cut (present s) (2^1570) 0 := propagate (add 1581 (c908 s h eq) (add 0 (c332 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c911 : Cut (present s) (2^441) 0 := propagate (add 1581 (c908 s h eq) (add 0 (c343 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c912 : Cut (present s) (2^531) 0 := propagate (add 1581 (c908 s h eq) (add 0 (c370 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c913 : Cut (present s) (2^513) 0 := propagate (add 1581 (c908 s h eq) (add 0 (c649 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c914 : Cut (present s) (2^417) 0 := propagate (add 1581 (c908 s h eq) (add 801 (c864 s h eq) (add 0 (c342 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c915 : Cut (present s) 0 (2^1642) := propagate (add 1570 (c910 s h eq) (add 1651 (c241 s h eq) (add 1654 (c244 s h eq) (add 2422 (c289 s h eq) (add 1750 (c261 s h eq) (add 2518 (c291 s h eq) (add 1648 (c889 s h eq) (add 1744 (c869 s h eq) (add 1738 (c258 s h eq) (add 2374 (c287 s h eq) (add 1606 (c231 s h eq) (add 1603 (c228 s h eq) (add 1600 (c225 s h eq) (add 1594 (c222 s h eq) (add 1747 (c805 s h eq) (add 2350 (c285 s h eq) (add 1579 (c219 s h eq) (add 1576 (c217 s h eq) (add 1558 (c871 s h eq) (add 1582 (c900 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c916 : Cut (present s) (2^899) 0 := propagate (add 1642 (c915 s h eq) (add 0 (c435 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c917 : Cut (present s) 0 (2^893) := propagate (add 899 (c916 s h eq) (add 875 (c168 s h eq) (add 995 (c196 s h eq) (add 2531 (c292 s h eq) (add 2435 (c290 s h eq) (add 989 (c192 s h eq) (add 851 (c161 s h eq) (add 2387 (c288 s h eq) (add 848 (c158 s h eq) (add 845 (c155 s h eq) (add 971 (c187 s h eq) (add 815 (c909 s h eq) (add 803 (c897 s h eq) (add 2351 (c286 s h eq) (add 812 (c152 s h eq) (add 809 (c149 s h eq) (add 992 (c907 s h eq) (add 791 (c147 s h eq) (add 827 (c899 s h eq) (add 896 (c174 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c918 : Cut (present s) (2^603) 0 := propagate (add 893 (c917 s h eq) (add 0 (c387 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c919 : Cut (present s) (2^696) 0 := propagate (add 893 (c917 s h eq) (add 0 (c388 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c920 : Cut (present s) (2^507) 0 := propagate (add 893 (c917 s h eq) (add 801 (c864 s h eq) (add 0 (c368 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c921 : Cut (present s) 0 0 := propagate (add 507 (c920 s h eq) (add 696 (c919 s h eq) (add 510 (c101 s h eq) (add 636 (c126 s h eq) (add 633 (c125 s h eq) (add 630 (c124 s h eq) (add 501 (c100 s h eq) (add 639 (c127 s h eq) (add 627 (c121 s h eq) (add 498 (c99 s h eq) (add 495 (c96 s h eq) (add 489 (c93 s h eq) (add 2037 (c281 s h eq) (add 729 (c144 s h eq) (add 471 (c92 s h eq) (add 726 (c143 s h eq) (add 468 (c91 s h eq) (add 723 (c140 s h eq) (add 465 (c90 s h eq) (add 720 (c137 s h eq) (add 543 (c905 s h eq) (add 462 (c89 s h eq) (add 1233 (c212 s h eq) (add 459 (c86 s h eq) (add 585 (c120 s h eq) (add 591 (c906 s h eq) (add 1989 (c280 s h eq) (add 450 (c85 s h eq) (add 513 (c913 s h eq) (add 603 (c918 s h eq) (add 699 (c886 s h eq) (add 534 (c903 s h eq) (add 567 (c119 s h eq) (add 564 (c118 s h eq) (add 561 (c117 s h eq) (add 1281 (c213 s h eq) (add 687 (c136 s h eq) (add 558 (c116 s h eq) (add 684 (c135 s h eq) (add 555 (c114 s h eq) (add 681 (c134 s h eq) (add 552 (c111 s h eq) (add 423 (c84 s h eq) (add 678 (c133 s h eq) (add 549 (c110 s h eq) (add 675 (c130 s h eq) (add 546 (c109 s h eq) (add 417 (c914 s h eq) (add 441 (c911 s h eq) (add 540 (c106 s h eq) (add 537 (c904 s h eq) (add 531 (c912 s h eq) (add 405 (c83 s h eq) (add 447 (c901 s h eq) (add 651 (c129 s h eq) (add 648 (c128 s h eq) (add 519 (c103 s h eq) (add 516 (c102 s h eq) (add 453 (c902 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
theorem close : False := c921 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch3x33
