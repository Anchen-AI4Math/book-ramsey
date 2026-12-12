module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch12x1
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 12) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 17214091328)
include s h in
private theorem c0 : Cut (present s) 0 413673920061489215433984407247952293763474375614311835534762284040453685928547765653470781373480954170772202915950609881296122151113079152519500311308911710243764653349872678091292078429308677572572121596621930895507456 := twoCut s h 0 0 1 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 424705224587693190031441863662814121354690601832482089731963060772918539701304769272405050879787831470615927410432170078526833029189089728886895101832832562990904861049966524767444801921527399295115126878870064192290816 := twoCut s h 0 0 2 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 (2^722 ||| 2^721 ||| 2^554 ||| 2^553 ||| 2^542 ||| 2^541 ||| 2^536 ||| 2^535 ||| 2^533 ||| 2^532) := twoCut s h 0 1 2 (by decide +kernel)
include s h in
private theorem c3 : Cut (present s) 0 131661808029361064474122541992202249544316172470474290896938957889657411706431738059855987100606116738608709863898114516322696806682779725395040361126073989754846342223650752839934282507553095228819445591564242224229100999549808158043220482537489286899542806927109262299798576702052364647531326323060875437512721666750074735365806697524459192563914773873444570420147733289826848369892651509013842153766576752855030269846329644551510133269480221823134506565695331773597920815807191337697471770647548745556953520105366099346246695311361485017241865832713835991318514739586318160181882133632482158152100707208119821461367600977005901184369820794129080159199504493111894532035918488963787209156255670274503999488 := fullCut s h 1 0 (by decide +kernel)
include s h in
private theorem c4 : Cut (present s) 0 10186838987765750707754187806252636779090336114330402378525810499526180664609696289801828824309522915926032919746294198633453193119586009214933300229445173766025948688247823133314792975304827452271688921344715762597371172197800447750142009221159852242963872407219499084203846858926926093543579286714392251722764053355178874885244429014853836067941248762934035370679736733122824804363013191981217778434597702702255891517818160335967087143702856945506074435861944493663277660194255498694916538994136663083043720488437075042579896841535867500445563733153882050233243684687556706106732159312471108060581972620340886379432358217949564281025275430367969618721534361801648616859837107546320583202132687908133524623154444632611029622051569664 := fullCut s h 1 2 (by decide +kernel)
include s h in
private theorem c5 : Cut (present s) 0 131661808029361064474122541992202249544316172470474290896938957889657411706431738059855987100606116738608709863898114516322696806682779725395040361126073989754846342223650752839934318706692798685330302445224772564838297401192391137344924967451044025843185770401709996921268866693190130543361154514072044751059573008234937556706296057469773563761873521802688330451511233080227414127699834632307300808146517556209930707101654098800585114259523990877553112410688568644204331252549239358744442296939723121530308477626230219801532950635176542861875718477680812269114336447583041578658773987224872707101839341578412001114004060752003765318656946582713130835063208630227364594428416698607334573058229090137331990528 := fullCut s h 2 0 (by decide +kernel)
include s h in
private theorem c6 : Cut (present s) 0 1243510618623748865692649878692948825572550795206347946597388976992941975660363316626199807654971059073002065398717553544122704238230714015494787625664694063235589439483376847328465939368265069857383901540276771441786004083786832639787787443355438602370235126107463470656607193484480593418948699216892593510994874478869891426201385521760206142935352371174040014455635719303443024119478667674577009414244726215742805519669969955693719985733275053656548868664179579095483949337483135252633471348504833424859921029991574483649507797624667435868789342750057340837766987427971312798925964403908042741653056294761676825406317470680856871783708815570830831488538494309764187302692765435705259507020242056070596266544852905132862254088192 := fullCut s h 2 1 (by decide +kernel)
include s h eq in
private theorem c7 : Cut (present s) (2^441) 0 := oneCut s h eq 441 4291 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^459) 0 := oneCut s h eq 459 5145 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^462) 0 := oneCut s h eq 462 5208 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^468) 0 := oneCut s h eq 468 4163 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^489) 0 := oneCut s h eq 489 4291 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^495) 0 := oneCut s h eq 495 4696 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^498) 0 := oneCut s h eq 498 4696 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^510) 0 := oneCut s h eq 510 5158 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^516) 0 := oneCut s h eq 516 4163 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^537) 0 := oneCut s h eq 537 4291 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^540) 0 := oneCut s h eq 540 4163 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^541) 0 := oneCut s h eq 541 4163 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^542) 0 := oneCut s h eq 542 4163 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^546) 0 := oneCut s h eq 546 5158 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^552) 0 := oneCut s h eq 552 4163 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^553) 0 := oneCut s h eq 553 4163 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^554) 0 := oneCut s h eq 554 4163 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^555) 0 := oneCut s h eq 555 5656 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^558) 0 := oneCut s h eq 558 9278 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^564) 0 := oneCut s h eq 564 4156 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^627) 0 := oneCut s h eq 627 80 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^630) 0 := oneCut s h eq 630 80 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^636) 0 := oneCut s h eq 636 80 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^648) 0 := oneCut s h eq 648 80 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^675) 0 := oneCut s h eq 675 192 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^678) 0 := oneCut s h eq 678 192 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^684) 0 := oneCut s h eq 684 192 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^696) 0 := oneCut s h eq 696 192 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^720) 0 := oneCut s h eq 720 80 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^721) 0 := oneCut s h eq 721 80 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^722) 0 := oneCut s h eq 722 80 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^723) 0 := oneCut s h eq 723 80 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^726) 0 := oneCut s h eq 726 80 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^789) 0 := oneCut s h eq 789 4696 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^791) 0 := oneCut s h eq 791 4696 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^807) 0 := oneCut s h eq 807 5388 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^809) 0 := oneCut s h eq 809 5388 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^810) 0 := oneCut s h eq 810 5164 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^812) 0 := oneCut s h eq 812 5164 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^843) 0 := oneCut s h eq 843 5208 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^845) 0 := oneCut s h eq 845 5208 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^846) 0 := oneCut s h eq 846 5208 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^848) 0 := oneCut s h eq 848 5208 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^849) 0 := oneCut s h eq 849 5208 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^851) 0 := oneCut s h eq 851 5208 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^873) 0 := oneCut s h eq 873 4696 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^875) 0 := oneCut s h eq 875 4696 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^894) 0 := oneCut s h eq 894 5158 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^896) 0 := oneCut s h eq 896 5158 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^969) 0 := oneCut s h eq 969 4163 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^971) 0 := oneCut s h eq 971 4163 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^987) 0 := oneCut s h eq 987 5201 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^989) 0 := oneCut s h eq 989 5201 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^990) 0 := oneCut s h eq 990 5968 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^993) 0 := oneCut s h eq 993 4163 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 5644 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 5644 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5164 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5164 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 528 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 528 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^1599) 0 := oneCut s h eq 1599 528 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^1600) 0 := oneCut s h eq 1600 528 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 528 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 528 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^1605) 0 := oneCut s h eq 1605 528 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^1606) 0 := oneCut s h eq 1606 528 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 1056 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^1651) 0 := oneCut s h eq 1651 1056 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^1653) 0 := oneCut s h eq 1653 1056 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^1654) 0 := oneCut s h eq 1654 1056 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 4163 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 4163 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^1744) 0 := oneCut s h eq 1744 5313 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 4163 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^2349) 0 := oneCut s h eq 2349 768 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 528 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 528 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^2422) 0 := oneCut s h eq 2422 4390 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^2435) 0 := oneCut s h eq 2435 768 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^532 ||| 2^813) 0 := pairCut s h eq 813 532 75502860 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^532 ||| 2^1581) 0 := pairCut s h eq 1581 532 75503116 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^447 ||| 2^532) 0 := pairCut s h eq 447 532 8454273 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^507 ||| 2^532) 0 := pairCut s h eq 507 532 8454273 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^531 ||| 2^532) 0 := pairCut s h eq 531 532 8454273 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^532 ||| 2^534) 0 := pairCut s h eq 534 532 142617667 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^532 ||| 2^543) 0 := pairCut s h eq 543 532 8454273 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^532 ||| 2^533) 0 := pairCut s h eq 533 532 8454273 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^532 ||| 2^536) 0 := pairCut s h eq 536 532 75508803 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^532 ||| 2^992) 0 := pairCut s h eq 992 532 75502914 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^801 ||| 2^1647) 0 := pairCut s h eq 1647 801 472126500 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^801 ||| 2^1746) 0 := pairCut s h eq 1746 801 339940944 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^827 ||| 2^1557) 0 := pairCut s h eq 827 1557 339940688 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^992 ||| 2^1557) 0 := pairCut s h eq 992 1557 339940440 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^1557 ||| 2^1558) 0 := pairCut s h eq 1558 1557 268898311 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^801 ||| 2^1557 ||| 2^1570) 0 := manyCut s h eq {801,1557,1570} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^1557 ||| 2^1642) 0 := pairCut s h eq 1642 1557 274206808 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^1557 ||| 2^1648) 0 := pairCut s h eq 1648 1557 274206808 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^992 ||| 2^1569) 0 := pairCut s h eq 992 1569 339940688 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^801 ||| 2^1558 ||| 2^1569) 0 := manyCut s h eq {801,1558,1569} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^1569 ||| 2^1570) 0 := pairCut s h eq 1570 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^801 ||| 2^1569 ||| 2^1642) 0 := manyCut s h eq {801,1569,1642} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^1569 ||| 2^1648) 0 := pairCut s h eq 1648 1569 100668452 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^827 ||| 2^1641) 0 := pairCut s h eq 827 1641 339940688 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^899 ||| 2^1641) 0 := pairCut s h eq 899 1641 69212195 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^1558 ||| 2^1641) 0 := pairCut s h eq 1558 1641 274206808 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^801 ||| 2^1570 ||| 2^1641) 0 := manyCut s h eq {801,1570,1641} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^1641 ||| 2^1642) 0 := pairCut s h eq 1642 1641 270274588 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^1641 ||| 2^1648) 0 := pairCut s h eq 1648 1641 274206808 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^825 ||| 2^992) 0 := pairCut s h eq 992 825 339940690 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^825 ||| 2^1558) 0 := pairCut s h eq 1558 825 407050576 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^825 ||| 2^1570) 0 := pairCut s h eq 1570 825 407050576 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^825 ||| 2^1642) 0 := pairCut s h eq 1642 825 335747408 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^532 ||| 2^1747) 0 := pairCut s h eq 1747 532 75503170 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^825 ||| 2^1557) 0 := pairCut s h eq 1557 825 407050576 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^825 ||| 2^1569) 0 := pairCut s h eq 1569 825 407050576 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^825 ||| 2^1641) 0 := pairCut s h eq 1641 825 335747408 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^1647 ||| 2^1648) 0 := pairCut s h eq 1647 1648 2359332 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^450 ||| 2^1743) 0 := pairCut s h eq 1743 450 474027073 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^532 ||| 2^1746) 0 := pairCut s h eq 1746 532 407049794 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^891 ||| 2^893) 0 := pairCut s h eq 893 891 18874656 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^891 ||| 2^899) 0 := pairCut s h eq 899 891 18874656 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^891 ||| 2^992) 0 := pairCut s h eq 992 891 83891282 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^891 ||| 2^1569) 0 := pairCut s h eq 1569 891 201333028 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^803 ||| 2^1747) 0 := pairCut s h eq 1747 803 339940944 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^803 ||| 2^1581) 0 := pairCut s h eq 1581 803 269422607 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^891 ||| 2^1647) 0 := pairCut s h eq 1647 891 69213220 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^803 ||| 2^1743) 0 := pairCut s h eq 1743 803 339940944 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^803 ||| 2^1746) 0 := pairCut s h eq 1746 803 339940944 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^803 ||| 2^1557 ||| 2^1570) 0 := manyCut s h eq {803,1557,1570} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^803 ||| 2^1570 ||| 2^1641) 0 := manyCut s h eq {803,1570,1641} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^827 ||| 2^1558) 0 := pairCut s h eq 1558 827 407050576 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^897 ||| 2^1570) 0 := pairCut s h eq 1570 897 336271652 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^897 ||| 2^1642) 0 := pairCut s h eq 1642 897 335746083 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^897 ||| 2^1569) 0 := pairCut s h eq 1569 897 336271652 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^897 ||| 2^1641) 0 := pairCut s h eq 1641 897 335746083 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^897 ||| 2^1647) 0 := pairCut s h eq 1647 897 69213220 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^897 ||| 2^1746) 0 := pairCut s h eq 1746 897 339940944 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^535 ||| 2^813) 0 := pairCut s h eq 813 535 75502860 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^535 ||| 2^1642) 0 := pairCut s h eq 1642 535 69213218 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^535 ||| 2^1648) 0 := pairCut s h eq 1648 535 69212354 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^535 ||| 2^1747) 0 := pairCut s h eq 1747 535 341974210 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^447 ||| 2^535) 0 := pairCut s h eq 447 535 75503650 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^450 ||| 2^535) 0 := pairCut s h eq 450 535 8519810 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^531 ||| 2^535) 0 := pairCut s h eq 531 535 142617667 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^534 ||| 2^535) 0 := pairCut s h eq 534 535 8519810 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^1558 ||| 2^1581) 0 := pairCut s h eq 1581 1558 268898311 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^1558 ||| 2^1647) 0 := pairCut s h eq 1647 1558 274206808 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^535 ||| 2^1743) 0 := pairCut s h eq 1743 535 407049281 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^1570 ||| 2^1581) 0 := pairCut s h eq 1581 1570 269422607 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^535 ||| 2^1641) 0 := pairCut s h eq 1641 535 69213218 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^1570 ||| 2^1647) 0 := pairCut s h eq 1647 1570 100668452 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^543 ||| 2^1570) 0 := pairCut s h eq 543 1570 142611748 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^533 ||| 2^535) 0 := pairCut s h eq 533 535 75508803 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^535 ||| 2^536) 0 := pairCut s h eq 536 535 8519810 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^507 ||| 2^891) 0 := pairCut s h eq 891 507 411638788 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^507 ||| 2^827) 0 := pairCut s h eq 827 507 402855248 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^899 ||| 2^1570) 0 := pairCut s h eq 899 1570 403379492 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^533 ||| 2^813) 0 := pairCut s h eq 813 533 75502860 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^533 ||| 2^1581) 0 := pairCut s h eq 1581 533 75503116 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^447 ||| 2^533) 0 := pairCut s h eq 447 533 8454273 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^507 ||| 2^533) 0 := pairCut s h eq 507 533 8454273 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^531 ||| 2^533) 0 := pairCut s h eq 531 533 8454273 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^533 ||| 2^534) 0 := pairCut s h eq 534 533 142617667 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^533 ||| 2^543) 0 := pairCut s h eq 543 533 8454273 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^533 ||| 2^992) 0 := pairCut s h eq 992 533 75502914 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^533 ||| 2^1747) 0 := pairCut s h eq 1747 533 75503170 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^533 ||| 2^1746) 0 := pairCut s h eq 1746 533 407049794 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^536 ||| 2^893) 0 := pairCut s h eq 893 536 471996610 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^536 ||| 2^899) 0 := pairCut s h eq 899 536 69213218 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^536 ||| 2^992) 0 := pairCut s h eq 992 536 340925634 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^447 ||| 2^536) 0 := pairCut s h eq 447 536 75503650 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^450 ||| 2^536) 0 := pairCut s h eq 450 536 8519810 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^531 ||| 2^536) 0 := pairCut s h eq 531 536 142617667 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^534 ||| 2^536) 0 := pairCut s h eq 534 536 8519810 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^803 ||| 2^813) 0 := pairCut s h eq 813 803 269422607 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^543 ||| 2^827) 0 := pairCut s h eq 543 827 83891244 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^1747) (2^536) := propagate (add 553 (c22 s h eq) (add 554 (c23 s h eq) (add 721 (c36 s h eq) (add 722 (c37 s h eq) (add 542 (c19 s h eq) (add 541 (c18 s h eq) (add 532 (c120 s h eq) (add 535 (c148 s h eq) (add 533 (c173 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^1648) (2^1746 ||| 2^1743 ||| 2^1581) := propagate (add 1602 (c70 s h eq) (add 1605 (c72 s h eq) (add 1575 (c62 s h eq) (add 1737 (c78 s h eq) (add 1578 (c64 s h eq) (add 2349 (c82 s h eq) (add 1749 (c81 s h eq) (add 1650 (c74 s h eq) (add 1653 (c76 s h eq) (add 1599 (c68 s h eq) (add 1593 (c66 s h eq) (add 1557 (c104 s h eq) (add 1569 (c109 s h eq) (add 1641 (c115 s h eq) (add 1647 (c124 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^1557) (2^1747 ||| 2^1648 ||| 2^1558 ||| 2^992 ||| 2^813 ||| 2^803) := propagate (add 1600 (c69 s h eq) (add 1603 (c71 s h eq) (add 1606 (c73 s h eq) (add 1576 (c63 s h eq) (add 1738 (c79 s h eq) (add 1579 (c65 s h eq) (add 2374 (c83 s h eq) (add 1744 (c80 s h eq) (add 2422 (c85 s h eq) (add 1651 (c75 s h eq) (add 1654 (c77 s h eq) (add 1594 (c67 s h eq) (add 2349 (c82 s h eq) (add 807 (c42 s h eq) (add 969 (c56 s h eq) (add 873 (c52 s h eq) (add 810 (c44 s h eq) (add 843 (c46 s h eq) (add 993 (c61 s h eq) (add 846 (c48 s h eq) (add 849 (c50 s h eq) (add 789 (c40 s h eq) (add 990 (c60 s h eq) (add 987 (c58 s h eq) (add 894 (c54 s h eq) (add 896 (c55 s h eq) (add 809 (c43 s h eq) (add 971 (c57 s h eq) (add 875 (c53 s h eq) (add 812 (c45 s h eq) (add 845 (c47 s h eq) (add 848 (c49 s h eq) (add 2387 (c84 s h eq) (add 851 (c51 s h eq) (add 791 (c41 s h eq) (add 2435 (c86 s h eq) (add 989 (c59 s h eq) (add 827 (c99 s h eq) (add 1642 (c103 s h eq) (add 825 (c121 s h eq) (add 1570 (c6 s h) (add 897 (c139 s h eq) (add 899 (c164 s h eq) (add 801 (c102 s h eq) (add 891 (c3 s h) (add 893 (c4 s h) (add 0 (c127 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^1569) (2^1747 ||| 2^1648 ||| 2^1558 ||| 2^813) := propagate (add 1600 (c69 s h eq) (add 1603 (c71 s h eq) (add 1606 (c73 s h eq) (add 1576 (c63 s h eq) (add 1738 (c79 s h eq) (add 1579 (c65 s h eq) (add 2374 (c83 s h eq) (add 1744 (c80 s h eq) (add 2422 (c85 s h eq) (add 1651 (c75 s h eq) (add 1654 (c77 s h eq) (add 1594 (c67 s h eq) (add 2349 (c82 s h eq) (add 807 (c42 s h eq) (add 969 (c56 s h eq) (add 873 (c52 s h eq) (add 810 (c44 s h eq) (add 843 (c46 s h eq) (add 993 (c61 s h eq) (add 846 (c48 s h eq) (add 849 (c50 s h eq) (add 789 (c40 s h eq) (add 990 (c60 s h eq) (add 987 (c58 s h eq) (add 894 (c54 s h eq) (add 1570 (c107 s h eq) (add 825 (c122 s h eq) (add 891 (c130 s h eq) (add 897 (c141 s h eq) (add 1642 (c6 s h) (add 801 (c3 s h) (add 0 (c108 s h eq) (nil (present s)))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^1641) (2^1747 ||| 2^1648 ||| 2^1558 ||| 2^992 ||| 2^813 ||| 2^803) := propagate (add 896 (c55 s h eq) (add 809 (c43 s h eq) (add 971 (c57 s h eq) (add 875 (c53 s h eq) (add 812 (c45 s h eq) (add 845 (c47 s h eq) (add 848 (c49 s h eq) (add 2387 (c84 s h eq) (add 851 (c51 s h eq) (add 791 (c41 s h eq) (add 2435 (c86 s h eq) (add 989 (c59 s h eq) (add 1600 (c69 s h eq) (add 1603 (c71 s h eq) (add 1606 (c73 s h eq) (add 1576 (c63 s h eq) (add 1738 (c79 s h eq) (add 1579 (c65 s h eq) (add 2374 (c83 s h eq) (add 1744 (c80 s h eq) (add 2422 (c85 s h eq) (add 1651 (c75 s h eq) (add 1654 (c77 s h eq) (add 1594 (c67 s h eq) (add 2349 (c82 s h eq) (add 807 (c42 s h eq) (add 969 (c56 s h eq) (add 873 (c52 s h eq) (add 810 (c44 s h eq) (add 843 (c46 s h eq) (add 993 (c61 s h eq) (add 846 (c48 s h eq) (add 849 (c50 s h eq) (add 789 (c40 s h eq) (add 990 (c60 s h eq) (add 987 (c58 s h eq) (add 894 (c54 s h eq) (add 827 (c110 s h eq) (add 899 (c111 s h eq) (add 1642 (c114 s h eq) (add 825 (c123 s h eq) (add 897 (c142 s h eq) (add 893 (c4 s h) (add 1570 (c6 s h) (add 891 (c127 s h eq) (add 801 (c113 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) 0 (2^1747 ||| 2^1746 ||| 2^1743 ||| 2^1581 ||| 2^1558 ||| 2^992 ||| 2^813 ||| 2^803) := propagate (add 1602 (c70 s h eq) (add 1605 (c72 s h eq) (add 1575 (c62 s h eq) (add 1737 (c78 s h eq) (add 1578 (c64 s h eq) (add 1749 (c81 s h eq) (add 1650 (c74 s h eq) (add 1653 (c76 s h eq) (add 1599 (c68 s h eq) (add 1593 (c66 s h eq) (add 2349 (c82 s h eq) (add 807 (c42 s h eq) (add 969 (c56 s h eq) (add 873 (c52 s h eq) (add 810 (c44 s h eq) (add 843 (c46 s h eq) (add 993 (c61 s h eq) (add 846 (c48 s h eq) (add 849 (c50 s h eq) (add 789 (c40 s h eq) (add 990 (c60 s h eq) (add 987 (c58 s h eq) (add 894 (c54 s h eq) (add 1600 (c69 s h eq) (add 1603 (c71 s h eq) (add 1606 (c73 s h eq) (add 1576 (c63 s h eq) (add 1738 (c79 s h eq) (add 1579 (c65 s h eq) (add 2374 (c83 s h eq) (add 1744 (c80 s h eq) (add 2422 (c85 s h eq) (add 1651 (c75 s h eq) (add 1654 (c77 s h eq) (add 1594 (c67 s h eq) (add 1648 (c185 s h eq) (add 1557 (c186 s h eq) (add 1569 (c187 s h eq) (add 1641 (c188 s h eq) (add 1647 (c5 s h) (add 801 (c97 s h eq) (add 891 (c133 s h eq) (add 897 (c143 s h eq) (add 1570 (c158 s h eq) (add 825 (c3 s h) (add 1642 (c6 s h) (add 0 (c119 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) 0 (2^1747 ||| 2^1746 ||| 2^1743 ||| 2^1581 ||| 2^992 ||| 2^813 ||| 2^803) := propagate (add 894 (c54 s h eq) (add 987 (c58 s h eq) (add 990 (c60 s h eq) (add 789 (c40 s h eq) (add 849 (c50 s h eq) (add 846 (c48 s h eq) (add 993 (c61 s h eq) (add 843 (c46 s h eq) (add 810 (c44 s h eq) (add 873 (c52 s h eq) (add 969 (c56 s h eq) (add 807 (c42 s h eq) (add 2349 (c82 s h eq) (add 1593 (c66 s h eq) (add 1599 (c68 s h eq) (add 1653 (c76 s h eq) (add 1650 (c74 s h eq) (add 1749 (c81 s h eq) (add 1578 (c64 s h eq) (add 1737 (c78 s h eq) (add 1575 (c62 s h eq) (add 1605 (c72 s h eq) (add 1602 (c70 s h eq) (add 1558 (c189 s h eq) (add 1557 (c101 s h eq) (add 1641 (c112 s h eq) (add 825 (c117 s h eq) (add 1647 (c154 s h eq) (add 1569 (c5 s h) (add 801 (c106 s h eq) (add 891 (c130 s h eq) (add 897 (c141 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) 0 (2^803 ||| 2^536 ||| 2^535 ||| 2^533) := propagate (add 553 (c22 s h eq) (add 721 (c36 s h eq) (add 541 (c18 s h eq) (add 516 (c15 s h eq) (add 648 (c30 s h eq) (add 537 (c16 s h eq) (add 540 (c17 s h eq) (add 542 (c19 s h eq) (add 546 (c20 s h eq) (add 675 (c31 s h eq) (add 678 (c32 s h eq) (add 552 (c21 s h eq) (add 554 (c23 s h eq) (add 555 (c24 s h eq) (add 684 (c33 s h eq) (add 558 (c25 s h eq) (add 564 (c26 s h eq) (add 696 (c34 s h eq) (add 441 (c7 s h eq) (add 726 (c39 s h eq) (add 459 (c8 s h eq) (add 462 (c9 s h eq) (add 720 (c35 s h eq) (add 722 (c37 s h eq) (add 723 (c38 s h eq) (add 468 (c10 s h eq) (add 636 (c29 s h eq) (add 489 (c11 s h eq) (add 495 (c12 s h eq) (add 498 (c13 s h eq) (add 627 (c27 s h eq) (add 630 (c28 s h eq) (add 510 (c14 s h eq) (add 1747 (c184 s h eq) (add 532 (c2 s h) (add 813 (c87 s h eq) (add 1581 (c88 s h eq) (add 447 (c89 s h eq) (add 507 (c90 s h eq) (add 531 (c91 s h eq) (add 534 (c92 s h eq) (add 543 (c93 s h eq) (add 992 (c96 s h eq) (add 1746 (c126 s h eq) (add 450 (c1 s h) (add 1743 (c125 s h eq) (add 0 (c190 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) 0 (2^803 ||| 2^536 ||| 2^535) := propagate (add 516 (c15 s h eq) (add 648 (c30 s h eq) (add 537 (c16 s h eq) (add 540 (c17 s h eq) (add 541 (c18 s h eq) (add 546 (c20 s h eq) (add 675 (c31 s h eq) (add 678 (c32 s h eq) (add 552 (c21 s h eq) (add 553 (c22 s h eq) (add 555 (c24 s h eq) (add 684 (c33 s h eq) (add 558 (c25 s h eq) (add 564 (c26 s h eq) (add 696 (c34 s h eq) (add 441 (c7 s h eq) (add 726 (c39 s h eq) (add 459 (c8 s h eq) (add 462 (c9 s h eq) (add 720 (c35 s h eq) (add 721 (c36 s h eq) (add 723 (c38 s h eq) (add 468 (c10 s h eq) (add 636 (c29 s h eq) (add 489 (c11 s h eq) (add 495 (c12 s h eq) (add 498 (c13 s h eq) (add 627 (c27 s h eq) (add 630 (c28 s h eq) (add 510 (c14 s h eq) (add 1747 (c184 s h eq) (add 533 (c191 s h eq) (add 532 (c94 s h eq) (add 813 (c165 s h eq) (add 1581 (c166 s h eq) (add 447 (c167 s h eq) (add 507 (c168 s h eq) (add 531 (c169 s h eq) (add 534 (c170 s h eq) (add 543 (c171 s h eq) (add 992 (c172 s h eq) (add 1746 (c174 s h eq) (add 450 (c0 s h) (add 1743 (c190 s h eq) (add 0 (c125 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) 0 (2^1746 ||| 2^1581 ||| 2^803 ||| 2^536) := propagate (add 1602 (c70 s h eq) (add 1605 (c72 s h eq) (add 1575 (c62 s h eq) (add 1737 (c78 s h eq) (add 1578 (c64 s h eq) (add 1749 (c81 s h eq) (add 1650 (c74 s h eq) (add 1653 (c76 s h eq) (add 1599 (c68 s h eq) (add 1593 (c66 s h eq) (add 2349 (c82 s h eq) (add 807 (c42 s h eq) (add 969 (c56 s h eq) (add 873 (c52 s h eq) (add 810 (c44 s h eq) (add 843 (c46 s h eq) (add 993 (c61 s h eq) (add 846 (c48 s h eq) (add 849 (c50 s h eq) (add 789 (c40 s h eq) (add 990 (c60 s h eq) (add 987 (c58 s h eq) (add 894 (c54 s h eq) (add 535 (c192 s h eq) (add 1641 (c157 s h eq) (add 1743 (c155 s h eq) (add 813 (c145 s h eq) (add 1747 (c184 s h eq) (add 992 (c190 s h eq) (add 1557 (c100 s h eq) (add 1569 (c105 s h eq) (add 825 (c116 s h eq) (add 891 (c129 s h eq) (add 1647 (c5 s h) (add 801 (c97 s h eq) (add 897 (c143 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^1581) (2^1747 ||| 2^1648 ||| 2^1642) := propagate (add 1600 (c69 s h eq) (add 1603 (c71 s h eq) (add 1606 (c73 s h eq) (add 1576 (c63 s h eq) (add 1738 (c79 s h eq) (add 1579 (c65 s h eq) (add 2374 (c83 s h eq) (add 1744 (c80 s h eq) (add 2422 (c85 s h eq) (add 1651 (c75 s h eq) (add 1654 (c77 s h eq) (add 1594 (c67 s h eq) (add 1558 (c153 s h eq) (add 1570 (c156 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^1570) (2^897 ||| 2^813 ||| 2^801 ||| 2^536 ||| 2^534 ||| 2^533 ||| 2^531 ||| 2^450 ||| 2^447) := propagate (add 2349 (c82 s h eq) (add 807 (c42 s h eq) (add 969 (c56 s h eq) (add 873 (c52 s h eq) (add 810 (c44 s h eq) (add 843 (c46 s h eq) (add 993 (c61 s h eq) (add 846 (c48 s h eq) (add 849 (c50 s h eq) (add 789 (c40 s h eq) (add 990 (c60 s h eq) (add 987 (c58 s h eq) (add 894 (c54 s h eq) (add 516 (c15 s h eq) (add 648 (c30 s h eq) (add 537 (c16 s h eq) (add 540 (c17 s h eq) (add 542 (c19 s h eq) (add 546 (c20 s h eq) (add 675 (c31 s h eq) (add 678 (c32 s h eq) (add 552 (c21 s h eq) (add 554 (c23 s h eq) (add 555 (c24 s h eq) (add 684 (c33 s h eq) (add 558 (c25 s h eq) (add 564 (c26 s h eq) (add 696 (c34 s h eq) (add 441 (c7 s h eq) (add 726 (c39 s h eq) (add 459 (c8 s h eq) (add 462 (c9 s h eq) (add 720 (c35 s h eq) (add 722 (c37 s h eq) (add 723 (c38 s h eq) (add 468 (c10 s h eq) (add 636 (c29 s h eq) (add 489 (c11 s h eq) (add 495 (c12 s h eq) (add 498 (c13 s h eq) (add 627 (c27 s h eq) (add 630 (c28 s h eq) (add 510 (c14 s h eq) (add 825 (c118 s h eq) (add 543 (c159 s h eq) (add 891 (c3 s h) (add 507 (c1 s h) (add 0 (c162 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) 0 (2^803 ||| 2^536) := propagate (add 1600 (c69 s h eq) (add 1603 (c71 s h eq) (add 1606 (c73 s h eq) (add 1576 (c63 s h eq) (add 1738 (c79 s h eq) (add 1579 (c65 s h eq) (add 2374 (c83 s h eq) (add 1744 (c80 s h eq) (add 2422 (c85 s h eq) (add 1651 (c75 s h eq) (add 1654 (c77 s h eq) (add 1594 (c67 s h eq) (add 2349 (c82 s h eq) (add 807 (c42 s h eq) (add 969 (c56 s h eq) (add 873 (c52 s h eq) (add 810 (c44 s h eq) (add 843 (c46 s h eq) (add 993 (c61 s h eq) (add 846 (c48 s h eq) (add 849 (c50 s h eq) (add 789 (c40 s h eq) (add 990 (c60 s h eq) (add 987 (c58 s h eq) (add 894 (c54 s h eq) (add 896 (c55 s h eq) (add 809 (c43 s h eq) (add 971 (c57 s h eq) (add 875 (c53 s h eq) (add 812 (c45 s h eq) (add 845 (c47 s h eq) (add 848 (c49 s h eq) (add 2387 (c84 s h eq) (add 851 (c51 s h eq) (add 791 (c41 s h eq) (add 2435 (c86 s h eq) (add 989 (c59 s h eq) (add 1747 (c184 s h eq) (add 535 (c192 s h eq) (add 813 (c145 s h eq) (add 1642 (c146 s h eq) (add 1648 (c147 s h eq) (add 447 (c149 s h eq) (add 450 (c150 s h eq) (add 531 (c151 s h eq) (add 534 (c152 s h eq) (add 533 (c160 s h eq) (add 1581 (c194 s h eq) (add 1746 (c193 s h eq) (add 801 (c98 s h eq) (add 897 (c144 s h eq) (add 1570 (c195 s h eq) (add 1558 (c6 s h) (add 825 (c117 s h eq) (add 827 (c138 s h eq) (add 891 (c3 s h) (add 893 (c127 s h eq) (add 899 (c128 s h eq) (add 992 (c129 s h eq) (add 0 (c4 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) 0 (2^803) := propagate (add 896 (c55 s h eq) (add 809 (c43 s h eq) (add 971 (c57 s h eq) (add 875 (c53 s h eq) (add 812 (c45 s h eq) (add 845 (c47 s h eq) (add 848 (c49 s h eq) (add 2387 (c84 s h eq) (add 851 (c51 s h eq) (add 791 (c41 s h eq) (add 2435 (c86 s h eq) (add 989 (c59 s h eq) (add 516 (c15 s h eq) (add 648 (c30 s h eq) (add 537 (c16 s h eq) (add 540 (c17 s h eq) (add 541 (c18 s h eq) (add 546 (c20 s h eq) (add 675 (c31 s h eq) (add 678 (c32 s h eq) (add 552 (c21 s h eq) (add 553 (c22 s h eq) (add 555 (c24 s h eq) (add 684 (c33 s h eq) (add 558 (c25 s h eq) (add 564 (c26 s h eq) (add 696 (c34 s h eq) (add 441 (c7 s h eq) (add 726 (c39 s h eq) (add 459 (c8 s h eq) (add 462 (c9 s h eq) (add 720 (c35 s h eq) (add 721 (c36 s h eq) (add 723 (c38 s h eq) (add 468 (c10 s h eq) (add 636 (c29 s h eq) (add 489 (c11 s h eq) (add 495 (c12 s h eq) (add 498 (c13 s h eq) (add 627 (c27 s h eq) (add 630 (c28 s h eq) (add 510 (c14 s h eq) (add 536 (c196 s h eq) (add 532 (c95 s h eq) (add 535 (c161 s h eq) (add 893 (c175 s h eq) (add 899 (c176 s h eq) (add 992 (c177 s h eq) (add 447 (c178 s h eq) (add 450 (c179 s h eq) (add 531 (c180 s h eq) (add 534 (c181 s h eq) (add 827 (c4 s h) (add 507 (c163 s h eq) (add 543 (c183 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^1747) 0 := propagate (add 803 (c197 s h eq) (add 0 (c131 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^1581) 0 := propagate (add 803 (c197 s h eq) (add 0 (c132 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^1743) 0 := propagate (add 803 (c197 s h eq) (add 0 (c134 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^1746) 0 := propagate (add 803 (c197 s h eq) (add 0 (c135 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^813) 0 := propagate (add 803 (c197 s h eq) (add 0 (c182 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^1648) 0 := propagate (add 1743 (c200 s h eq) (add 1746 (c201 s h eq) (add 1581 (c199 s h eq) (add 0 (c185 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^1570) (2^1569) := propagate (add 803 (c197 s h eq) (add 1602 (c70 s h eq) (add 1605 (c72 s h eq) (add 1575 (c62 s h eq) (add 1737 (c78 s h eq) (add 1746 (c201 s h eq) (add 1578 (c64 s h eq) (add 2349 (c82 s h eq) (add 1581 (c199 s h eq) (add 1743 (c200 s h eq) (add 1749 (c81 s h eq) (add 1650 (c74 s h eq) (add 1653 (c76 s h eq) (add 1599 (c68 s h eq) (add 1593 (c66 s h eq) (add 1641 (c137 s h eq) (add 1647 (c158 s h eq) (add 1557 (c136 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) 0 (2^1558) := propagate (add 1600 (c69 s h eq) (add 1603 (c71 s h eq) (add 1606 (c73 s h eq) (add 1576 (c63 s h eq) (add 1738 (c79 s h eq) (add 1648 (c203 s h eq) (add 1579 (c65 s h eq) (add 2374 (c83 s h eq) (add 1744 (c80 s h eq) (add 1747 (c198 s h eq) (add 2422 (c85 s h eq) (add 1651 (c75 s h eq) (add 1654 (c77 s h eq) (add 1594 (c67 s h eq) (add 1602 (c70 s h eq) (add 1605 (c72 s h eq) (add 1575 (c62 s h eq) (add 1737 (c78 s h eq) (add 1746 (c201 s h eq) (add 1578 (c64 s h eq) (add 1581 (c199 s h eq) (add 1743 (c200 s h eq) (add 1749 (c81 s h eq) (add 1650 (c74 s h eq) (add 1653 (c76 s h eq) (add 1599 (c68 s h eq) (add 1593 (c66 s h eq) (add 2349 (c82 s h eq) (add 807 (c42 s h eq) (add 969 (c56 s h eq) (add 873 (c52 s h eq) (add 810 (c44 s h eq) (add 843 (c46 s h eq) (add 993 (c61 s h eq) (add 813 (c202 s h eq) (add 846 (c48 s h eq) (add 849 (c50 s h eq) (add 789 (c40 s h eq) (add 990 (c60 s h eq) (add 987 (c58 s h eq) (add 894 (c54 s h eq) (add 1569 (c187 s h eq) (add 1570 (c204 s h eq) (add 1642 (c6 s h) (add 1557 (c103 s h eq) (add 1641 (c114 s h eq) (add 825 (c119 s h eq) (add 897 (c140 s h eq) (add 1647 (c5 s h) (add 801 (c97 s h eq) (add 891 (c133 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^1557) 0 := propagate (add 1558 (c205 s h eq) (add 0 (c101 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^1641) 0 := propagate (add 1558 (c205 s h eq) (add 0 (c112 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^825) 0 := propagate (add 1558 (c205 s h eq) (add 0 (c117 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^1647) 0 := propagate (add 1558 (c205 s h eq) (add 0 (c154 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) 0 (2^1569) := propagate (add 1647 (c209 s h eq) (add 1593 (c66 s h eq) (add 1599 (c68 s h eq) (add 1653 (c76 s h eq) (add 1650 (c74 s h eq) (add 1749 (c81 s h eq) (add 1641 (c207 s h eq) (add 1743 (c200 s h eq) (add 1581 (c199 s h eq) (add 2349 (c82 s h eq) (add 1578 (c64 s h eq) (add 1746 (c201 s h eq) (add 1737 (c78 s h eq) (add 1575 (c62 s h eq) (add 1605 (c72 s h eq) (add 1602 (c70 s h eq) (add 1557 (c206 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^801) 0 := propagate (add 1569 (c210 s h eq) (add 1558 (c205 s h eq) (add 0 (c106 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^891) 0 := propagate (add 1569 (c210 s h eq) (add 0 (c130 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) (2^897) 0 := propagate (add 1569 (c210 s h eq) (add 0 (c141 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) 0 0 := propagate (add 891 (c212 s h eq) (add 801 (c211 s h eq) (add 894 (c54 s h eq) (add 987 (c58 s h eq) (add 990 (c60 s h eq) (add 789 (c40 s h eq) (add 849 (c50 s h eq) (add 846 (c48 s h eq) (add 813 (c202 s h eq) (add 993 (c61 s h eq) (add 843 (c46 s h eq) (add 810 (c44 s h eq) (add 873 (c52 s h eq) (add 969 (c56 s h eq) (add 807 (c42 s h eq) (add 2349 (c82 s h eq) (add 825 (c208 s h eq) (add 897 (c213 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
theorem close : False := c214 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch12x1
