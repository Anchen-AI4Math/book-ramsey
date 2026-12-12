module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch20x29
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 20) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 8724817936)
include s h in
private theorem c0 : Cut (present s) 0 23016818265834848330439240436665590682547328656134748188875241819861377643633976675203402358561126577494306720062712205124268360472742054741499910263902758512150292364946442456952163851451375206256840103283044390942015488 := twoCut s h 0 0 2 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 (2^722 ||| 2^721 ||| 2^698 ||| 2^697 ||| 2^686 ||| 2^685 ||| 2^680 ||| 2^679 ||| 2^677 ||| 2^676) := twoCut s h 0 1 2 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 414188520216775168309491905660739864590685897797809833465894191310109988697490352891083259581876271648067823561717389175222022953285695406172224485861685155349042264829958214612416911311549827557606311776820198452999866759794100253069991793343809756325678244323025860363972243364371125269508909540160507570290688 := fullCut s h 1 0 (by decide +kernel)
include s h in
private theorem c3 : Cut (present s) 0 3911899996829639409977483258153711489856869693979306882456127625887765227149388162875304074283349257911347770605387559755297953241165649752988570412566040929635548820582894413011364113689780792103695080862893305728162487413223516407886936211948116469748218826832583601897350768192818725888796786337414906024903481945673587076804640768 := fullCut s h 1 1 (by decide +kernel)
include s h in
private theorem c4 : Cut (present s) 0 1656754080867100673237967622642959458362743591191239332887599577495828924893710911148129646356976339430835834478742635901745988672642659591525572128003661111084146565308122717955917858626907686201435329244093123006834967102359065958518281687786335423705343147964762041392944897648484275573635832819494333691461632 := fullCut s h 1 2 (by decide +kernel)
include s h in
private theorem c5 : Cut (present s) 0 36199139703456510856853660530340609196401642582979301704484913554738943642963474600734621470289991137765895829828191011169313546851341484862821340489359945314371197958747929243760031363499790400565757807183123293458654379940803450383997328662428316874300880935767762677312005584963282900673390830150387723327775911566305020999682966604463102804642505710550211906547232726378679257875139036123651867334681822346435554499265726772067851918358287580778560320798993287304158432896819706946246783424318757138732555385515221729673216 := fullCut s h 2 0 (by decide +kernel)
include s h in
private theorem c6 : Cut (present s) 0 72398279406913021713707321060681218392803282320363779264292413177804329142932875735908977651175440599918988779114064018710060277435452064994980645893283351560622893628930129798135153614057530814931696600017510987488065779389968471995769705415672449150525653998663065165312430074118620232843022931269890795624613541129613124715188577092114555366168815085056293302468266018788812227479667836517328882661536844080683148689117144476574862050432353031311450238286227800341984937514142615632773481655134787193359782190478932169457664 := fullCut s h 2 1 (by decide +kernel)
include s h eq in
private theorem c7 : Cut (present s) (2^489) 0 := oneCut s h eq 489 4243 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^495) 0 := oneCut s h eq 495 5157 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^498) 0 := oneCut s h eq 498 5158 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^507) 0 := oneCut s h eq 507 5265 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^516) 0 := oneCut s h eq 516 4115 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^531) 0 := oneCut s h eq 531 144 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^534) 0 := oneCut s h eq 534 144 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^540) 0 := oneCut s h eq 540 144 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^552) 0 := oneCut s h eq 552 144 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^585) 0 := oneCut s h eq 585 4243 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^594) 0 := oneCut s h eq 594 5190 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^603) 0 := oneCut s h eq 603 5257 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^606) 0 := oneCut s h eq 606 5186 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^612) 0 := oneCut s h eq 612 4115 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^627) 0 := oneCut s h eq 627 144 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^630) 0 := oneCut s h eq 630 144 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^636) 0 := oneCut s h eq 636 144 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^648) 0 := oneCut s h eq 648 144 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^676) 0 := oneCut s h eq 676 5265 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^677) 0 := oneCut s h eq 677 5265 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^678) 0 := oneCut s h eq 678 5442 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^680) 0 := oneCut s h eq 680 5442 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^681) 0 := oneCut s h eq 681 4243 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^684) 0 := oneCut s h eq 684 4115 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^685) 0 := oneCut s h eq 685 4115 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^686) 0 := oneCut s h eq 686 4115 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^696) 0 := oneCut s h eq 696 4115 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^697) 0 := oneCut s h eq 697 4115 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^698) 0 := oneCut s h eq 698 4115 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^702) 0 := oneCut s h eq 702 4202 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^708) 0 := oneCut s h eq 708 4115 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^720) 0 := oneCut s h eq 720 144 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^721) 0 := oneCut s h eq 721 144 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^722) 0 := oneCut s h eq 722 144 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^723) 0 := oneCut s h eq 723 144 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^726) 0 := oneCut s h eq 726 4210 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^732) 0 := oneCut s h eq 732 144 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^807) 0 := oneCut s h eq 807 5388 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^809) 0 := oneCut s h eq 809 5388 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^811) 0 := oneCut s h eq 811 5134 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^825) 0 := oneCut s h eq 825 4115 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^826) 0 := oneCut s h eq 826 4115 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^827) 0 := oneCut s h eq 827 4115 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^832) 0 := oneCut s h eq 832 5265 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^833) 0 := oneCut s h eq 833 5265 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^835) 0 := oneCut s h eq 835 5382 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^844) 0 := oneCut s h eq 844 5265 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^845) 0 := oneCut s h eq 845 5265 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^846) 0 := oneCut s h eq 846 5442 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^848) 0 := oneCut s h eq 848 5442 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^849) 0 := oneCut s h eq 849 4115 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^852) 0 := oneCut s h eq 852 5164 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^853) 0 := oneCut s h eq 853 5164 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^854) 0 := oneCut s h eq 854 5164 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^880) 0 := oneCut s h eq 880 5156 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^895) 0 := oneCut s h eq 895 9582 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^901) 0 := oneCut s h eq 901 4115 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^904) 0 := oneCut s h eq 904 4396 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^915) 0 := oneCut s h eq 915 5137 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^916) 0 := oneCut s h eq 916 5137 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^917) 0 := oneCut s h eq 917 5137 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^919) 0 := oneCut s h eq 919 5139 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^922) 0 := oneCut s h eq 922 4115 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^925) 0 := oneCut s h eq 925 1056 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^928) 0 := oneCut s h eq 928 4149 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^936) 0 := oneCut s h eq 936 5412 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^938) 0 := oneCut s h eq 938 5412 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^939) 0 := oneCut s h eq 939 5169 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^940) 0 := oneCut s h eq 940 5169 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^941) 0 := oneCut s h eq 941 5169 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^943) 0 := oneCut s h eq 943 5170 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^949) 0 := oneCut s h eq 949 4156 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^970) 0 := oneCut s h eq 970 5186 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^987) 0 := oneCut s h eq 987 5448 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^989) 0 := oneCut s h eq 989 5448 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^991) 0 := oneCut s h eq 991 4426 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^994) 0 := oneCut s h eq 994 4426 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^997) 0 := oneCut s h eq 997 4115 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^1000) 0 := oneCut s h eq 1000 4428 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^1011) 0 := oneCut s h eq 1011 5139 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^1012) 0 := oneCut s h eq 1012 5139 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^1013) 0 := oneCut s h eq 1013 5139 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^1015) 0 := oneCut s h eq 1015 1026 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^1018) 0 := oneCut s h eq 1018 4115 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^1032) 0 := oneCut s h eq 1032 5194 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^1033) 0 := oneCut s h eq 1033 5194 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^1034) 0 := oneCut s h eq 1034 5194 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^1039) 0 := oneCut s h eq 1039 4186 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^1045) 0 := oneCut s h eq 1045 4428 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^1081) 0 := oneCut s h eq 1081 4115 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^1084) 0 := oneCut s h eq 1084 5480 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^1105) 0 := oneCut s h eq 1105 5472 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^1108) 0 := oneCut s h eq 1108 5139 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 5644 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 5644 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5196 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5196 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 4115 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 4115 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^1599) 0 := oneCut s h eq 1599 5137 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^1600) 0 := oneCut s h eq 1600 5137 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^1605) 0 := oneCut s h eq 1605 4115 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 5668 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 5668 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 5412 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^1651) 0 := oneCut s h eq 1651 5668 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 5698 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 5698 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^1746) 0 := oneCut s h eq 1746 5194 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^1747) 0 := oneCut s h eq 1747 5194 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^510 ||| 2^679) 0 := pairCut s h eq 510 679 8519810 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^675 ||| 2^679) 0 := pairCut s h eq 675 679 409080849 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^679 ||| 2^831) 0 := pairCut s h eq 831 679 403903505 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^679 ||| 2^843) 0 := pairCut s h eq 843 679 403903505 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^679 ||| 2^855) 0 := pairCut s h eq 855 679 270340125 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^679 ||| 2^1603) 0 := pairCut s h eq 1603 679 338828434 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^679 ||| 2^1642) 0 := pairCut s h eq 1642 679 134353937 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^679 ||| 2^1581) 0 := pairCut s h eq 1581 679 75503116 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^679 ||| 2^808) 0 := pairCut s h eq 808 679 75502604 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^679 ||| 2^847) 0 := pairCut s h eq 847 679 67247170 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^801 ||| 2^803) 0 := pairCut s h eq 801 803 16908546 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^687 ||| 2^891) 0 := pairCut s h eq 687 891 337976612 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^891 ||| 2^1569) 0 := pairCut s h eq 1569 891 201333028 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^803 ||| 2^1602) 0 := pairCut s h eq 1602 803 336795184 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^803 ||| 2^1641) 0 := pairCut s h eq 1641 803 336795184 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^891 ||| 2^1653) 0 := pairCut s h eq 1653 891 69213476 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^679 ||| 2^976) 0 := pairCut s h eq 976 679 423762066 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^679 ||| 2^988) 0 := pairCut s h eq 988 679 71309458 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^679 ||| 2^1744) 0 := pairCut s h eq 1744 679 474093714 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^679 ||| 2^1750) 0 := pairCut s h eq 1750 679 4325442 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^591 ||| 2^1743) 0 := pairCut s h eq 1743 591 411376648 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^891 ||| 2^1749) 0 := pairCut s h eq 1749 891 83891778 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^1557 ||| 2^1558) 0 := pairCut s h eq 1558 1557 201333904 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^803 ||| 2^1557 ||| 2^1570) 0 := manyCut s h eq {803,1557,1570} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^1557 ||| 2^1654) 0 := pairCut s h eq 1654 1557 270995495 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^699 ||| 2^1743) 0 := pairCut s h eq 1743 699 342367816 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^891 ||| 2^893) 0 := pairCut s h eq 891 893 18874656 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^801 ||| 2^1569) 0 := pairCut s h eq 1569 801 336272448 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^801 ||| 2^1602) 0 := pairCut s h eq 1602 801 336795184 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^801 ||| 2^1641) 0 := pairCut s h eq 1641 801 336795184 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^801 ||| 2^1653) 0 := pairCut s h eq 1653 801 83891252 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^801 ||| 2^1749) 0 := pairCut s h eq 1749 801 340401474 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^790 ||| 2^801) 0 := pairCut s h eq 790 801 16908546 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^801 ||| 2^802) 0 := pairCut s h eq 802 801 16908546 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^801 ||| 2^874) 0 := pairCut s h eq 874 801 16908546 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^892 ||| 2^893) 0 := pairCut s h eq 892 893 18874656 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^801 ||| 2^898) 0 := pairCut s h eq 898 801 16908546 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^801 ||| 2^1557 ||| 2^1570) 0 := manyCut s h eq {801,1557,1570} {0,1} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^687 ||| 2^937) 0 := pairCut s h eq 937 687 69212293 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^687 ||| 2^1021) 0 := pairCut s h eq 1021 687 342103396 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^687 ||| 2^1024) 0 := pairCut s h eq 1024 687 337975445 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^801 ||| 2^893 ||| 2^1036) 0 := manyCut s h eq {801,893,1036} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^893 ||| 2^1060) 0 := pairCut s h eq 1060 893 18874656 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^1035 ||| 2^1558) 0 := pairCut s h eq 1558 1035 345053512 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^1035 ||| 2^1557) 0 := pairCut s h eq 1557 1035 403904840 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^1035 ||| 2^1569) 0 := pairCut s h eq 1569 1035 337190472 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^1035 ||| 2^1602) 0 := pairCut s h eq 1602 1035 68163912 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^1035 ||| 2^1641) 0 := pairCut s h eq 1641 1035 68163912 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^1035 ||| 2^1653) 0 := pairCut s h eq 1653 1035 68163108 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^1035 ||| 2^1743) 0 := pairCut s h eq 1743 1035 357047880 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^1035 ||| 2^1749) 0 := pairCut s h eq 1749 1035 71310658 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^801 ||| 2^1037) 0 := pairCut s h eq 801 1037 83892554 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^1037 ||| 2^1557) 0 := pairCut s h eq 1557 1037 403904840 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^1037 ||| 2^1602) 0 := pairCut s h eq 1602 1037 68163912 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^1037 ||| 2^1641) 0 := pairCut s h eq 1641 1037 68163912 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) 0 (2^679) := propagate (add 722 (c40 s h eq) (add 697 (c34 s h eq) (add 698 (c35 s h eq) (add 686 (c32 s h eq) (add 685 (c31 s h eq) (add 680 (c28 s h eq) (add 721 (c39 s h eq) (add 677 (c26 s h eq) (add 676 (c25 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))) (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^510) 0 := propagate (add 679 (c172 s h eq) (add 0 (c117 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^675) 0 := propagate (add 679 (c172 s h eq) (add 0 (c118 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^831) 0 := propagate (add 679 (c172 s h eq) (add 0 (c119 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^843) 0 := propagate (add 679 (c172 s h eq) (add 0 (c120 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^855) 0 := propagate (add 679 (c172 s h eq) (add 0 (c121 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^1603) 0 := propagate (add 679 (c172 s h eq) (add 0 (c122 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^1642) 0 := propagate (add 679 (c172 s h eq) (add 0 (c123 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^1581) 0 := propagate (add 679 (c172 s h eq) (add 0 (c124 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^808) 0 := propagate (add 679 (c172 s h eq) (add 0 (c125 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^847) 0 := propagate (add 679 (c172 s h eq) (add 0 (c126 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^976) 0 := propagate (add 679 (c172 s h eq) (add 0 (c133 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^988) 0 := propagate (add 679 (c172 s h eq) (add 0 (c134 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^1744) 0 := propagate (add 679 (c172 s h eq) (add 0 (c135 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^1750) 0 := propagate (add 679 (c172 s h eq) (add 0 (c136 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^1749) 0 := propagate (add 807 (c44 s h eq) (add 936 (c72 s h eq) (add 855 (c177 s h eq) (add 939 (c74 s h eq) (add 843 (c176 s h eq) (add 1032 (c91 s h eq) (add 846 (c55 s h eq) (add 849 (c57 s h eq) (add 1011 (c86 s h eq) (add 915 (c65 s h eq) (add 852 (c58 s h eq) (add 831 (c175 s h eq) (add 825 (c47 s h eq) (add 987 (c80 s h eq) (add 891 (c138 s h eq) (add 801 (c148 s h eq) (add 1035 (c167 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^1743) 0 := propagate (add 516 (c11 s h eq) (add 648 (c24 s h eq) (add 531 (c12 s h eq) (add 534 (c13 s h eq) (add 540 (c14 s h eq) (add 675 (c174 s h eq) (add 677 (c26 s h eq) (add 678 (c27 s h eq) (add 680 (c28 s h eq) (add 552 (c15 s h eq) (add 681 (c29 s h eq) (add 684 (c30 s h eq) (add 686 (c32 s h eq) (add 696 (c33 s h eq) (add 698 (c35 s h eq) (add 510 (c173 s h eq) (add 702 (c36 s h eq) (add 708 (c37 s h eq) (add 585 (c16 s h eq) (add 732 (c43 s h eq) (add 720 (c38 s h eq) (add 722 (c40 s h eq) (add 594 (c17 s h eq) (add 723 (c41 s h eq) (add 726 (c42 s h eq) (add 603 (c18 s h eq) (add 636 (c23 s h eq) (add 606 (c19 s h eq) (add 612 (c20 s h eq) (add 489 (c7 s h eq) (add 495 (c8 s h eq) (add 498 (c9 s h eq) (add 627 (c21 s h eq) (add 630 (c22 s h eq) (add 507 (c10 s h eq) (add 807 (c44 s h eq) (add 936 (c72 s h eq) (add 855 (c177 s h eq) (add 939 (c74 s h eq) (add 843 (c176 s h eq) (add 1032 (c91 s h eq) (add 846 (c55 s h eq) (add 849 (c57 s h eq) (add 1011 (c86 s h eq) (add 915 (c65 s h eq) (add 852 (c58 s h eq) (add 831 (c175 s h eq) (add 825 (c47 s h eq) (add 987 (c80 s h eq) (add 833 (c51 s h eq) (add 1034 (c93 s h eq) (add 809 (c45 s h eq) (add 938 (c73 s h eq) (add 1013 (c88 s h eq) (add 941 (c76 s h eq) (add 845 (c54 s h eq) (add 848 (c56 s h eq) (add 989 (c81 s h eq) (add 917 (c67 s h eq) (add 854 (c60 s h eq) (add 827 (c49 s h eq) (add 901 (c63 s h eq) (add 904 (c64 s h eq) (add 1033 (c92 s h eq) (add 1039 (c94 s h eq) (add 916 (c66 s h eq) (add 1045 (c95 s h eq) (add 919 (c68 s h eq) (add 922 (c69 s h eq) (add 925 (c70 s h eq) (add 928 (c71 s h eq) (add 808 (c181 s h eq) (add 811 (c46 s h eq) (add 940 (c75 s h eq) (add 943 (c77 s h eq) (add 949 (c78 s h eq) (add 1081 (c96 s h eq) (add 826 (c48 s h eq) (add 1084 (c97 s h eq) (add 832 (c50 s h eq) (add 835 (c52 s h eq) (add 970 (c79 s h eq) (add 844 (c53 s h eq) (add 847 (c182 s h eq) (add 976 (c183 s h eq) (add 1105 (c98 s h eq) (add 1108 (c99 s h eq) (add 853 (c59 s h eq) (add 988 (c184 s h eq) (add 991 (c82 s h eq) (add 994 (c83 s h eq) (add 997 (c84 s h eq) (add 1000 (c85 s h eq) (add 880 (c61 s h eq) (add 1012 (c87 s h eq) (add 1015 (c89 s h eq) (add 1018 (c90 s h eq) (add 895 (c62 s h eq) (add 591 (c137 s h eq) (add 699 (c142 s h eq) (add 1035 (c166 s h eq) (add 687 (c0 s h) (add 891 (c128 s h eq) (add 937 (c155 s h eq) (add 1021 (c156 s h eq) (add 1024 (c157 s h eq) (add 801 (c2 s h) (add 803 (c127 s h eq) (add 790 (c149 s h eq) (add 802 (c150 s h eq) (add 874 (c151 s h eq) (add 898 (c153 s h eq) (add 1037 (c168 s h eq) (add 893 (c4 s h) (add 892 (c152 s h eq) (add 1060 (c159 s h eq) (add 1036 (c158 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^1558) (2^1653 ||| 2^1641 ||| 2^1602) := propagate (add 1605 (c108 s h eq) (add 1575 (c100 s h eq) (add 1737 (c113 s h eq) (add 1578 (c102 s h eq) (add 1581 (c180 s h eq) (add 1743 (c188 s h eq) (add 1647 (c109 s h eq) (add 1746 (c115 s h eq) (add 1650 (c111 s h eq) (add 1749 (c187 s h eq) (add 1599 (c106 s h eq) (add 1593 (c104 s h eq) (add 807 (c44 s h eq) (add 936 (c72 s h eq) (add 855 (c177 s h eq) (add 939 (c74 s h eq) (add 843 (c176 s h eq) (add 1032 (c91 s h eq) (add 846 (c55 s h eq) (add 849 (c57 s h eq) (add 1011 (c86 s h eq) (add 915 (c65 s h eq) (add 852 (c58 s h eq) (add 831 (c175 s h eq) (add 825 (c47 s h eq) (add 987 (c80 s h eq) (add 1557 (c139 s h eq) (add 1035 (c160 s h eq) (add 1569 (c5 s h) (add 891 (c129 s h eq) (add 801 (c144 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^1569) 0 := propagate (add 807 (c44 s h eq) (add 936 (c72 s h eq) (add 855 (c177 s h eq) (add 939 (c74 s h eq) (add 843 (c176 s h eq) (add 1032 (c91 s h eq) (add 846 (c55 s h eq) (add 849 (c57 s h eq) (add 1011 (c86 s h eq) (add 915 (c65 s h eq) (add 852 (c58 s h eq) (add 831 (c175 s h eq) (add 825 (c47 s h eq) (add 987 (c80 s h eq) (add 891 (c129 s h eq) (add 801 (c144 s h eq) (add 1035 (c162 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) 0 (2^1654 ||| 2^1653 ||| 2^1641 ||| 2^1602) := propagate (add 1600 (c107 s h eq) (add 1603 (c178 s h eq) (add 1576 (c101 s h eq) (add 1738 (c114 s h eq) (add 1642 (c179 s h eq) (add 1579 (c103 s h eq) (add 1744 (c185 s h eq) (add 1648 (c110 s h eq) (add 1747 (c116 s h eq) (add 1651 (c112 s h eq) (add 1750 (c186 s h eq) (add 1594 (c105 s h eq) (add 1605 (c108 s h eq) (add 1575 (c100 s h eq) (add 1737 (c113 s h eq) (add 1578 (c102 s h eq) (add 1581 (c180 s h eq) (add 1743 (c188 s h eq) (add 1647 (c109 s h eq) (add 1746 (c115 s h eq) (add 1650 (c111 s h eq) (add 1749 (c187 s h eq) (add 1599 (c106 s h eq) (add 1593 (c104 s h eq) (add 1569 (c190 s h eq) (add 807 (c44 s h eq) (add 936 (c72 s h eq) (add 855 (c177 s h eq) (add 939 (c74 s h eq) (add 843 (c176 s h eq) (add 1032 (c91 s h eq) (add 846 (c55 s h eq) (add 849 (c57 s h eq) (add 1011 (c86 s h eq) (add 915 (c65 s h eq) (add 852 (c58 s h eq) (add 831 (c175 s h eq) (add 825 (c47 s h eq) (add 987 (c80 s h eq) (add 833 (c51 s h eq) (add 1034 (c93 s h eq) (add 809 (c45 s h eq) (add 938 (c73 s h eq) (add 1013 (c88 s h eq) (add 941 (c76 s h eq) (add 845 (c54 s h eq) (add 848 (c56 s h eq) (add 989 (c81 s h eq) (add 917 (c67 s h eq) (add 854 (c60 s h eq) (add 827 (c49 s h eq) (add 1558 (c189 s h eq) (add 1570 (c6 s h) (add 1557 (c5 s h) (add 1035 (c161 s h eq) (add 1037 (c169 s h eq) (add 801 (c154 s h eq) (add 803 (c140 s h eq) (add 891 (c2 s h) (add 893 (c4 s h) (add 0 (c143 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^1602) 0 := propagate (add 833 (c51 s h eq) (add 1034 (c93 s h eq) (add 809 (c45 s h eq) (add 938 (c73 s h eq) (add 1013 (c88 s h eq) (add 941 (c76 s h eq) (add 845 (c54 s h eq) (add 848 (c56 s h eq) (add 989 (c81 s h eq) (add 917 (c67 s h eq) (add 854 (c60 s h eq) (add 827 (c49 s h eq) (add 807 (c44 s h eq) (add 936 (c72 s h eq) (add 855 (c177 s h eq) (add 939 (c74 s h eq) (add 843 (c176 s h eq) (add 1032 (c91 s h eq) (add 846 (c55 s h eq) (add 849 (c57 s h eq) (add 1011 (c86 s h eq) (add 915 (c65 s h eq) (add 852 (c58 s h eq) (add 831 (c175 s h eq) (add 825 (c47 s h eq) (add 987 (c80 s h eq) (add 803 (c130 s h eq) (add 801 (c145 s h eq) (add 1035 (c163 s h eq) (add 1037 (c170 s h eq) (add 893 (c4 s h) (add 891 (c2 s h) (add 0 (c143 s h eq) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^1641) 0 := propagate (add 833 (c51 s h eq) (add 1034 (c93 s h eq) (add 809 (c45 s h eq) (add 938 (c73 s h eq) (add 1013 (c88 s h eq) (add 941 (c76 s h eq) (add 845 (c54 s h eq) (add 848 (c56 s h eq) (add 989 (c81 s h eq) (add 917 (c67 s h eq) (add 854 (c60 s h eq) (add 827 (c49 s h eq) (add 807 (c44 s h eq) (add 936 (c72 s h eq) (add 855 (c177 s h eq) (add 939 (c74 s h eq) (add 843 (c176 s h eq) (add 1032 (c91 s h eq) (add 846 (c55 s h eq) (add 849 (c57 s h eq) (add 1011 (c86 s h eq) (add 915 (c65 s h eq) (add 852 (c58 s h eq) (add 831 (c175 s h eq) (add 825 (c47 s h eq) (add 987 (c80 s h eq) (add 803 (c131 s h eq) (add 801 (c146 s h eq) (add 1035 (c164 s h eq) (add 1037 (c171 s h eq) (add 893 (c4 s h) (add 891 (c2 s h) (add 0 (c143 s h eq) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^1653) 0 := propagate (add 807 (c44 s h eq) (add 936 (c72 s h eq) (add 855 (c177 s h eq) (add 939 (c74 s h eq) (add 843 (c176 s h eq) (add 1032 (c91 s h eq) (add 846 (c55 s h eq) (add 849 (c57 s h eq) (add 1011 (c86 s h eq) (add 915 (c65 s h eq) (add 852 (c58 s h eq) (add 831 (c175 s h eq) (add 825 (c47 s h eq) (add 987 (c80 s h eq) (add 891 (c132 s h eq) (add 801 (c147 s h eq) (add 1035 (c165 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) 0 (2^1557) := propagate (add 1641 (c193 s h eq) (add 1593 (c104 s h eq) (add 1599 (c106 s h eq) (add 1749 (c187 s h eq) (add 1650 (c111 s h eq) (add 1746 (c115 s h eq) (add 1647 (c109 s h eq) (add 1743 (c188 s h eq) (add 1581 (c180 s h eq) (add 1578 (c102 s h eq) (add 1653 (c194 s h eq) (add 1737 (c113 s h eq) (add 1575 (c100 s h eq) (add 1605 (c108 s h eq) (add 1569 (c190 s h eq) (add 1602 (c192 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) 0 (2^1654) := propagate (add 1653 (c194 s h eq) (add 1602 (c192 s h eq) (add 1641 (c193 s h eq) (add 0 (c191 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) 0 0 := propagate (add 1557 (c195 s h eq) (add 1654 (c196 s h eq) (add 0 (c141 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
theorem close : False := c197 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch20x29
