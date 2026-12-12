module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch9x52
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 9) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 17248160352)
include s h in
private theorem c0 : Cut (present s) 0 45195254643857844452391522552056186625577606347100238851651090198334737047605512822775010547367720684817863232302911182932782907548852314508285640124427901619847928352274073680486718365629736091473054204894415921552031744 := fullCut s h 0 1 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 131661808029361064474122541992202249544316172470474290896938957889657411706431738059855987100606116738608709863898114516322696806682779725395040361126073989754846342223650752839934282507553095228819445591564242224229100999549808158043220482537489286899542806927109262299798576702052364647531326323060875437512721666750074735365806697524459192563914773873444570420147733289826848369892651509013842153766576752855030269846329644551510133269480221823134506565695331773597920815807191337697471770647548745556953520105366099346246695311361485017241865832713835991318514739586318160181882133632482158152100707208119821461367600977005901184369820794129080159199504493111894532035918488963787209156255670274503999488 := fullCut s h 1 0 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 98521061380535406738371357960340798550671679490072019840614393003574840954990572617487597269042883013256254278833738007996886158899600264931972355904199847965759265535618950366668985056050173183329079519440045546898027242240292814291981702708475088280327590080361859630586416438882637864541550706720105554919191997874908775180859349604139829031061276449704651707797390240288283690571014377277502754983443609056493086349331936519463699933526416831148440371978533723858267968237644126232623467861980673534670538747497605673557392086076687244980515937118103968948989311471274089201083731664943094285910663692634846352235572413522561005694427595308064407336398282199490592266321704463090479125165874927129227915939760494347610202271657030734355306907662255390720 := fullCut s h 1 1 (by decide +kernel)
include s h in
private theorem c3 : Cut (present s) 0 10186838987765750707754188332899868896534594010820570347334808676790870546506859877557660382939169741652985159170242601057920147554425464807391365520232400497144850268409267637610751994690196346874700281081845792809752087475582814007110906137563850442196504580101429234160994457098153801980628485908699059932222643480484167128746179065740503068240190226160825468516506988781920298141294872572150937741991182272861927573186775402274098181889696037472756370705198008016170119697457119109338202706265046566464457621478637509382659718211751786627190392643090452069423092731961300214824677829315406575564005406521038873790046590664821034036131255349729922537046910375290692712416572389530144009454819220276780066369498672668918142394695680 := fullCut s h 1 2 (by decide +kernel)
include s h in
private theorem c4 : Cut (present s) 0 131661808029361064474122541992202249544316172470474290896938957889657411706431738059855987100621896526729467247742735807394045622719773973655740500903369182282700201063075349260746496757744702557223539560238878943788777605243547517133491490249863081367485816316075004353758780298009296947450610509398675120787982325680672194292869173059050965025353837387839832379189032911252743597053915697949673816782326298261859265006729274213217034120042049446588865825168210288898541652614811056087406568983409097113231778859170089310330059118614777387484047318704512841436875308326567342664116121697026263523536489630775015428199168659410272636528989843672088965346111959357445180450935888767355552628058004100179034112 := fullCut s h 2 0 (by decide +kernel)
include s h eq in
private theorem c5 : Cut (present s) (2^451) 0 := oneCut s h eq 451 4182 (by decide +kernel)
include s h eq in
private theorem c6 : Cut (present s) (2^496) 0 := oneCut s h eq 496 5161 (by decide +kernel)
include s h eq in
private theorem c7 : Cut (present s) (2^499) 0 := oneCut s h eq 499 5254 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^517) 0 := oneCut s h eq 517 1032 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^532) 0 := oneCut s h eq 532 5281 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^547) 0 := oneCut s h eq 547 4182 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^553) 0 := oneCut s h eq 553 5672 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^565) 0 := oneCut s h eq 565 1032 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^637) 0 := oneCut s h eq 637 80 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^721) 0 := oneCut s h eq 721 80 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^733) 0 := oneCut s h eq 733 80 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^789) 0 := oneCut s h eq 789 5382 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^791) 0 := oneCut s h eq 791 5382 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^810) 0 := oneCut s h eq 810 1028 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^811) 0 := oneCut s h eq 811 1028 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^812) 0 := oneCut s h eq 812 1028 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^813) 0 := oneCut s h eq 813 1028 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^814) 0 := oneCut s h eq 814 1028 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^815) 0 := oneCut s h eq 815 1028 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^825) 0 := oneCut s h eq 825 5202 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^826) 0 := oneCut s h eq 826 5202 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^827) 0 := oneCut s h eq 827 5202 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^832) 0 := oneCut s h eq 832 4436 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^835) 0 := oneCut s h eq 835 4182 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^838) 0 := oneCut s h eq 838 4182 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^846) 0 := oneCut s h eq 846 5142 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^847) 0 := oneCut s h eq 847 5142 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^848) 0 := oneCut s h eq 848 5142 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^849) 0 := oneCut s h eq 849 5458 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^851) 0 := oneCut s h eq 851 5458 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^853) 0 := oneCut s h eq 853 4436 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^856) 0 := oneCut s h eq 856 4436 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^859) 0 := oneCut s h eq 859 4182 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^862) 0 := oneCut s h eq 862 4182 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^883) 0 := oneCut s h eq 883 5382 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^891) 0 := oneCut s h eq 891 4182 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^892) 0 := oneCut s h eq 892 4182 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^893) 0 := oneCut s h eq 893 4182 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^897) 0 := oneCut s h eq 897 1056 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^898) 0 := oneCut s h eq 898 1056 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^899) 0 := oneCut s h eq 899 1056 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^901) 0 := oneCut s h eq 901 5160 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^904) 0 := oneCut s h eq 904 1056 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^907) 0 := oneCut s h eq 907 1028 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^910) 0 := oneCut s h eq 910 1028 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^916) 0 := oneCut s h eq 916 5488 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^919) 0 := oneCut s h eq 919 5394 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^922) 0 := oneCut s h eq 922 5458 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^937) 0 := oneCut s h eq 937 5672 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^940) 0 := oneCut s h eq 940 1056 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^943) 0 := oneCut s h eq 943 5936 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^946) 0 := oneCut s h eq 946 1056 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^969) 0 := oneCut s h eq 969 320 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^970) 0 := oneCut s h eq 970 320 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^971) 0 := oneCut s h eq 971 320 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^976) 0 := oneCut s h eq 976 320 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^979) 0 := oneCut s h eq 979 4182 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^982) 0 := oneCut s h eq 982 4182 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^987) 0 := oneCut s h eq 987 320 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^988) 0 := oneCut s h eq 988 320 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^989) 0 := oneCut s h eq 989 320 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^990) 0 := oneCut s h eq 990 320 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^991) 0 := oneCut s h eq 991 320 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^992) 0 := oneCut s h eq 992 320 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^993) 0 := oneCut s h eq 993 4171 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^997) 0 := oneCut s h eq 997 320 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^1000) 0 := oneCut s h eq 1000 320 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^1003) 0 := oneCut s h eq 1003 4174 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^1012) 0 := oneCut s h eq 1012 80 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^1015) 0 := oneCut s h eq 1015 80 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^1018) 0 := oneCut s h eq 1018 80 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^1033) 0 := oneCut s h eq 1033 80 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^1036) 0 := oneCut s h eq 1036 80 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^1039) 0 := oneCut s h eq 1039 80 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^1060) 0 := oneCut s h eq 1060 320 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^1063) 0 := oneCut s h eq 1063 320 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^1066) 0 := oneCut s h eq 1066 320 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^1081) 0 := oneCut s h eq 1081 320 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^1084) 0 := oneCut s h eq 1084 4201 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^1087) 0 := oneCut s h eq 1087 320 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^1569) 0 := oneCut s h eq 1569 4436 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 5672 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5134 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^1581) 0 := oneCut s h eq 1581 5134 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 5202 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^1599) 0 := oneCut s h eq 1599 5968 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 4182 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^1605) 0 := oneCut s h eq 1605 4182 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^1641) 0 := oneCut s h eq 1641 4436 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 5161 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^1743) 0 := oneCut s h eq 1743 1088 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^1746) 0 := oneCut s h eq 1746 4182 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 4182 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^1989) 0 := oneCut s h eq 1989 4182 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 5161 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^2349) 0 := oneCut s h eq 2349 768 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 768 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^2351) 0 := oneCut s h eq 2351 768 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 4182 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 768 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^2422) 0 := oneCut s h eq 2422 768 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^2435) 0 := oneCut s h eq 2435 4649 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^2518) 0 := oneCut s h eq 2518 4182 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^894 ||| 2^1557) 0 := pairCut s h eq 894 1557 470160424 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^790 ||| 2^1557) 0 := pairCut s h eq 790 1557 67378182 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^801 ||| 2^803) 0 := pairCut s h eq 803 801 273944660 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^801 ||| 2^809) 0 := pairCut s h eq 809 801 83893284 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^801 ||| 2^845) 0 := pairCut s h eq 845 801 83897460 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^801 ||| 2^875) 0 := pairCut s h eq 875 801 273944660 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^801 ||| 2^896) 0 := pairCut s h eq 896 801 273944660 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^803 ||| 2^807) 0 := pairCut s h eq 803 807 151002148 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^807 ||| 2^809) 0 := pairCut s h eq 809 807 273813586 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^790 ||| 2^807) 0 := pairCut s h eq 790 807 17039620 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^802 ||| 2^807) 0 := pairCut s h eq 802 807 151002148 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^807 ||| 2^808) 0 := pairCut s h eq 808 807 273813586 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^807 ||| 2^850) 0 := pairCut s h eq 850 807 357831762 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^807 ||| 2^880) 0 := pairCut s h eq 880 807 273813586 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^807 ||| 2^886) 0 := pairCut s h eq 886 807 17039620 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^844 ||| 2^845) 0 := pairCut s h eq 844 845 17826064 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^845 ||| 2^850) 0 := pairCut s h eq 850 845 17826064 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^807 ||| 2^845 ||| 2^874) 0 := manyCut s h eq {807,845,874} {0} {1} 0 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^807 ||| 2^845 ||| 2^895) 0 := manyCut s h eq {807,845,895} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^807 ||| 2^844 ||| 2^875) 0 := manyCut s h eq {807,844,875} {0} {1} 0 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^874 ||| 2^875) 0 := pairCut s h eq 874 875 273944660 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^875 ||| 2^880) 0 := pairCut s h eq 880 875 69211425 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^875 ||| 2^886) 0 := pairCut s h eq 886 875 69211429 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^875 ||| 2^895) 0 := pairCut s h eq 895 875 273944660 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^807 ||| 2^844 ||| 2^896) 0 := manyCut s h eq {807,844,896} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^874 ||| 2^896) 0 := pairCut s h eq 874 896 273944660 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^880 ||| 2^896) 0 := pairCut s h eq 880 896 69213476 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^886 ||| 2^896) 0 := pairCut s h eq 886 896 69213220 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^895 ||| 2^896) 0 := pairCut s h eq 895 896 2621480 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^803 ||| 2^843) 0 := pairCut s h eq 803 843 151006324 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^843 ||| 2^845) 0 := pairCut s h eq 845 843 17826064 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^790 ||| 2^843) 0 := pairCut s h eq 790 843 357831686 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^802 ||| 2^843) 0 := pairCut s h eq 802 843 151006324 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^843 ||| 2^844) 0 := pairCut s h eq 844 843 17826064 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^843 ||| 2^850) 0 := pairCut s h eq 850 843 17826064 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^808 ||| 2^809) 0 := pairCut s h eq 808 809 273813586 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^809 ||| 2^850) 0 := pairCut s h eq 850 809 357831762 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^809 ||| 2^843 ||| 2^874) 0 := manyCut s h eq {809,843,874} {0} {1} 0 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^809 ||| 2^880) 0 := pairCut s h eq 880 809 273813586 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^809 ||| 2^886) 0 := pairCut s h eq 886 809 17039620 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^809 ||| 2^843 ||| 2^895) 0 := manyCut s h eq {809,843,895} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^808 ||| 2^843 ||| 2^875) 0 := manyCut s h eq {808,843,875} {0} {1} 0 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^808 ||| 2^843 ||| 2^896) 0 := manyCut s h eq {808,843,896} {3} {1} 0 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^803 ||| 2^873) 0 := pairCut s h eq 803 873 273944660 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^873 ||| 2^875) 0 := pairCut s h eq 875 873 273944660 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^873 ||| 2^896) 0 := pairCut s h eq 896 873 273944660 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^790 ||| 2^873) 0 := pairCut s h eq 790 873 352719956 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^802 ||| 2^873) 0 := pairCut s h eq 802 873 273944660 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^809 ||| 2^844 ||| 2^873) 0 := manyCut s h eq {809,844,873} {0} {1} 0 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^873 ||| 2^874) 0 := pairCut s h eq 874 873 273944660 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^873 ||| 2^895) 0 := pairCut s h eq 895 873 273944660 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^808 ||| 2^845 ||| 2^873) 0 := manyCut s h eq {808,845,873} {0} {1} 0 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^873 ||| 2^880) 0 := pairCut s h eq 880 873 69211425 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^873 ||| 2^886) 0 := pairCut s h eq 886 873 69211429 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^894 ||| 2^1650) 0 := pairCut s h eq 894 1650 69213224 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^894 ||| 2^1653) 0 := pairCut s h eq 894 1653 69213224 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^801 ||| 2^1737) 0 := pairCut s h eq 801 1737 407050324 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^807 ||| 2^1737) 0 := pairCut s h eq 807 1737 474027052 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^873 ||| 2^1737) 0 := pairCut s h eq 873 1737 407050324 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^448 ||| 2^1737) 0 := pairCut s h eq 448 1737 71308355 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^469 ||| 2^1737) 0 := pairCut s h eq 469 1737 339940492 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^535 ||| 2^1737) 0 := pairCut s h eq 535 1737 67246657 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^541 ||| 2^1737) 0 := pairCut s h eq 541 1737 339941443 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^544 ||| 2^1737) 0 := pairCut s h eq 544 1737 67179587 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^685 ||| 2^843) 0 := pairCut s h eq 843 685 342104260 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^685 ||| 2^894) 0 := pairCut s h eq 894 685 69212353 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^1737) (2^873 ||| 2^469) := propagate (add 451 (c5 s h eq) (add 547 (c10 s h eq) (add 517 (c8 s h eq) (add 553 (c11 s h eq) (add 721 (c14 s h eq) (add 496 (c6 s h eq) (add 565 (c12 s h eq) (add 499 (c7 s h eq) (add 532 (c9 s h eq) (add 733 (c15 s h eq) (add 637 (c13 s h eq) (add 897 (c43 s h eq) (add 2349 (c100 s h eq) (add 969 (c57 s h eq) (add 810 (c18 s h eq) (add 993 (c69 s h eq) (add 990 (c66 s h eq) (add 813 (c21 s h eq) (add 846 (c30 s h eq) (add 849 (c33 s h eq) (add 789 (c16 s h eq) (add 825 (c24 s h eq) (add 987 (c63 s h eq) (add 891 (c40 s h eq) (add 801 (c164 s h eq) (add 807 (c165 s h eq) (add 448 (c167 s h eq) (add 535 (c169 s h eq) (add 541 (c170 s h eq) (add 544 (c171 s h eq) (add 685 (c0 s h) (add 843 (c172 s h eq) (add 894 (c173 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^801) (2^875) := propagate (add 2435 (c106 s h eq) (add 791 (c17 s h eq) (add 812 (c20 s h eq) (add 2351 (c102 s h eq) (add 899 (c45 s h eq) (add 815 (c23 s h eq) (add 827 (c26 s h eq) (add 971 (c59 s h eq) (add 2387 (c104 s h eq) (add 848 (c32 s h eq) (add 992 (c68 s h eq) (add 851 (c34 s h eq) (add 989 (c65 s h eq) (add 893 (c42 s h eq) (add 803 (c110 s h eq) (add 809 (c111 s h eq) (add 845 (c112 s h eq) (add 896 (c114 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^807 ||| 2^845) 0 := propagate (add 898 (c44 s h eq) (add 901 (c46 s h eq) (add 904 (c47 s h eq) (add 1033 (c76 s h eq) (add 907 (c48 s h eq) (add 1036 (c77 s h eq) (add 910 (c49 s h eq) (add 1039 (c78 s h eq) (add 916 (c50 s h eq) (add 919 (c51 s h eq) (add 922 (c52 s h eq) (add 1060 (c79 s h eq) (add 1063 (c80 s h eq) (add 937 (c53 s h eq) (add 1066 (c81 s h eq) (add 811 (c19 s h eq) (add 940 (c54 s h eq) (add 2350 (c101 s h eq) (add 814 (c22 s h eq) (add 943 (c55 s h eq) (add 946 (c56 s h eq) (add 1081 (c82 s h eq) (add 826 (c25 s h eq) (add 1084 (c83 s h eq) (add 1087 (c84 s h eq) (add 832 (c27 s h eq) (add 835 (c28 s h eq) (add 2374 (c103 s h eq) (add 838 (c29 s h eq) (add 970 (c58 s h eq) (add 847 (c31 s h eq) (add 976 (c60 s h eq) (add 979 (c61 s h eq) (add 2518 (c107 s h eq) (add 853 (c35 s h eq) (add 982 (c62 s h eq) (add 856 (c36 s h eq) (add 859 (c37 s h eq) (add 988 (c64 s h eq) (add 862 (c38 s h eq) (add 991 (c67 s h eq) (add 997 (c70 s h eq) (add 1000 (c71 s h eq) (add 1003 (c72 s h eq) (add 883 (c39 s h eq) (add 1012 (c73 s h eq) (add 2422 (c105 s h eq) (add 1018 (c75 s h eq) (add 1015 (c74 s h eq) (add 892 (c41 s h eq) (add 886 (c122 s h eq) (add 880 (c121 s h eq) (add 850 (c120 s h eq) (add 808 (c119 s h eq) (add 802 (c118 s h eq) (add 790 (c117 s h eq) (add 844 (c123 s h eq) (add 874 (c125 s h eq) (add 895 (c126 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^807) (2^875) := propagate (add 2435 (c106 s h eq) (add 791 (c17 s h eq) (add 812 (c20 s h eq) (add 2351 (c102 s h eq) (add 899 (c45 s h eq) (add 815 (c23 s h eq) (add 827 (c26 s h eq) (add 971 (c59 s h eq) (add 2387 (c104 s h eq) (add 848 (c32 s h eq) (add 992 (c68 s h eq) (add 851 (c34 s h eq) (add 989 (c65 s h eq) (add 893 (c42 s h eq) (add 898 (c44 s h eq) (add 901 (c46 s h eq) (add 904 (c47 s h eq) (add 1033 (c76 s h eq) (add 907 (c48 s h eq) (add 1036 (c77 s h eq) (add 910 (c49 s h eq) (add 1039 (c78 s h eq) (add 916 (c50 s h eq) (add 919 (c51 s h eq) (add 922 (c52 s h eq) (add 1060 (c79 s h eq) (add 1063 (c80 s h eq) (add 937 (c53 s h eq) (add 1066 (c81 s h eq) (add 811 (c19 s h eq) (add 940 (c54 s h eq) (add 2350 (c101 s h eq) (add 814 (c22 s h eq) (add 943 (c55 s h eq) (add 946 (c56 s h eq) (add 1081 (c82 s h eq) (add 826 (c25 s h eq) (add 1084 (c83 s h eq) (add 1087 (c84 s h eq) (add 832 (c27 s h eq) (add 835 (c28 s h eq) (add 2374 (c103 s h eq) (add 838 (c29 s h eq) (add 970 (c58 s h eq) (add 847 (c31 s h eq) (add 976 (c60 s h eq) (add 979 (c61 s h eq) (add 2518 (c107 s h eq) (add 853 (c35 s h eq) (add 982 (c62 s h eq) (add 856 (c36 s h eq) (add 859 (c37 s h eq) (add 988 (c64 s h eq) (add 862 (c38 s h eq) (add 991 (c67 s h eq) (add 997 (c70 s h eq) (add 1000 (c71 s h eq) (add 1003 (c72 s h eq) (add 883 (c39 s h eq) (add 1012 (c73 s h eq) (add 2422 (c105 s h eq) (add 1018 (c75 s h eq) (add 1015 (c74 s h eq) (add 892 (c41 s h eq) (add 803 (c115 s h eq) (add 809 (c116 s h eq) (add 790 (c117 s h eq) (add 802 (c118 s h eq) (add 808 (c119 s h eq) (add 850 (c120 s h eq) (add 880 (c121 s h eq) (add 886 (c122 s h eq) (add 845 (c176 s h eq) (add 896 (c3 s h) (add 844 (c132 s h eq) (add 874 (c133 s h eq) (add 895 (c136 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^843 ||| 2^896) 0 := propagate (add 898 (c44 s h eq) (add 901 (c46 s h eq) (add 904 (c47 s h eq) (add 1033 (c76 s h eq) (add 907 (c48 s h eq) (add 1036 (c77 s h eq) (add 910 (c49 s h eq) (add 1039 (c78 s h eq) (add 916 (c50 s h eq) (add 919 (c51 s h eq) (add 922 (c52 s h eq) (add 1060 (c79 s h eq) (add 1063 (c80 s h eq) (add 937 (c53 s h eq) (add 1066 (c81 s h eq) (add 811 (c19 s h eq) (add 940 (c54 s h eq) (add 2350 (c101 s h eq) (add 814 (c22 s h eq) (add 943 (c55 s h eq) (add 946 (c56 s h eq) (add 1081 (c82 s h eq) (add 826 (c25 s h eq) (add 1084 (c83 s h eq) (add 1087 (c84 s h eq) (add 832 (c27 s h eq) (add 835 (c28 s h eq) (add 2374 (c103 s h eq) (add 838 (c29 s h eq) (add 970 (c58 s h eq) (add 847 (c31 s h eq) (add 976 (c60 s h eq) (add 979 (c61 s h eq) (add 2518 (c107 s h eq) (add 853 (c35 s h eq) (add 982 (c62 s h eq) (add 856 (c36 s h eq) (add 859 (c37 s h eq) (add 988 (c64 s h eq) (add 862 (c38 s h eq) (add 991 (c67 s h eq) (add 997 (c70 s h eq) (add 1000 (c71 s h eq) (add 1003 (c72 s h eq) (add 883 (c39 s h eq) (add 1012 (c73 s h eq) (add 2422 (c105 s h eq) (add 1018 (c75 s h eq) (add 1015 (c74 s h eq) (add 892 (c41 s h eq) (add 850 (c142 s h eq) (add 844 (c141 s h eq) (add 802 (c140 s h eq) (add 790 (c139 s h eq) (add 874 (c133 s h eq) (add 880 (c134 s h eq) (add 886 (c135 s h eq) (add 895 (c136 s h eq) (add 808 (c150 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^843) (2^875) := propagate (add 2435 (c106 s h eq) (add 791 (c17 s h eq) (add 812 (c20 s h eq) (add 2351 (c102 s h eq) (add 899 (c45 s h eq) (add 815 (c23 s h eq) (add 827 (c26 s h eq) (add 971 (c59 s h eq) (add 2387 (c104 s h eq) (add 848 (c32 s h eq) (add 992 (c68 s h eq) (add 851 (c34 s h eq) (add 989 (c65 s h eq) (add 893 (c42 s h eq) (add 898 (c44 s h eq) (add 901 (c46 s h eq) (add 904 (c47 s h eq) (add 1033 (c76 s h eq) (add 907 (c48 s h eq) (add 1036 (c77 s h eq) (add 910 (c49 s h eq) (add 1039 (c78 s h eq) (add 916 (c50 s h eq) (add 919 (c51 s h eq) (add 922 (c52 s h eq) (add 1060 (c79 s h eq) (add 1063 (c80 s h eq) (add 937 (c53 s h eq) (add 1066 (c81 s h eq) (add 811 (c19 s h eq) (add 940 (c54 s h eq) (add 2350 (c101 s h eq) (add 814 (c22 s h eq) (add 943 (c55 s h eq) (add 946 (c56 s h eq) (add 1081 (c82 s h eq) (add 826 (c25 s h eq) (add 1084 (c83 s h eq) (add 1087 (c84 s h eq) (add 832 (c27 s h eq) (add 835 (c28 s h eq) (add 2374 (c103 s h eq) (add 838 (c29 s h eq) (add 970 (c58 s h eq) (add 847 (c31 s h eq) (add 976 (c60 s h eq) (add 979 (c61 s h eq) (add 2518 (c107 s h eq) (add 853 (c35 s h eq) (add 982 (c62 s h eq) (add 856 (c36 s h eq) (add 859 (c37 s h eq) (add 988 (c64 s h eq) (add 862 (c38 s h eq) (add 991 (c67 s h eq) (add 997 (c70 s h eq) (add 1000 (c71 s h eq) (add 1003 (c72 s h eq) (add 883 (c39 s h eq) (add 1012 (c73 s h eq) (add 2422 (c105 s h eq) (add 1018 (c75 s h eq) (add 1015 (c74 s h eq) (add 892 (c41 s h eq) (add 803 (c137 s h eq) (add 845 (c138 s h eq) (add 790 (c139 s h eq) (add 802 (c140 s h eq) (add 844 (c141 s h eq) (add 850 (c142 s h eq) (add 896 (c178 s h eq) (add 809 (c3 s h) (add 808 (c143 s h eq) (add 874 (c145 s h eq) (add 880 (c146 s h eq) (add 886 (c147 s h eq) (add 895 (c148 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^1737) (2^469) := propagate (add 873 (c166 s h eq) (add 0 (c174 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^801) 0 := propagate (add 875 (c113 s h eq) (add 0 (c175 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^807) (2^790) := propagate (add 898 (c44 s h eq) (add 901 (c46 s h eq) (add 904 (c47 s h eq) (add 1033 (c76 s h eq) (add 907 (c48 s h eq) (add 1036 (c77 s h eq) (add 910 (c49 s h eq) (add 1039 (c78 s h eq) (add 916 (c50 s h eq) (add 919 (c51 s h eq) (add 922 (c52 s h eq) (add 1060 (c79 s h eq) (add 1063 (c80 s h eq) (add 937 (c53 s h eq) (add 1066 (c81 s h eq) (add 811 (c19 s h eq) (add 940 (c54 s h eq) (add 2350 (c101 s h eq) (add 814 (c22 s h eq) (add 943 (c55 s h eq) (add 946 (c56 s h eq) (add 1081 (c82 s h eq) (add 826 (c25 s h eq) (add 1084 (c83 s h eq) (add 1087 (c84 s h eq) (add 832 (c27 s h eq) (add 835 (c28 s h eq) (add 2374 (c103 s h eq) (add 838 (c29 s h eq) (add 970 (c58 s h eq) (add 847 (c31 s h eq) (add 976 (c60 s h eq) (add 979 (c61 s h eq) (add 2518 (c107 s h eq) (add 853 (c35 s h eq) (add 982 (c62 s h eq) (add 856 (c36 s h eq) (add 859 (c37 s h eq) (add 988 (c64 s h eq) (add 862 (c38 s h eq) (add 991 (c67 s h eq) (add 997 (c70 s h eq) (add 1000 (c71 s h eq) (add 1003 (c72 s h eq) (add 883 (c39 s h eq) (add 1012 (c73 s h eq) (add 2422 (c105 s h eq) (add 1018 (c75 s h eq) (add 1015 (c74 s h eq) (add 892 (c41 s h eq) (add 802 (c118 s h eq) (add 808 (c119 s h eq) (add 850 (c120 s h eq) (add 880 (c121 s h eq) (add 886 (c122 s h eq) (add 875 (c177 s h eq) (add 844 (c127 s h eq) (add 874 (c128 s h eq) (add 895 (c131 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^1557) (2^873) := propagate (add 897 (c43 s h eq) (add 2349 (c100 s h eq) (add 969 (c57 s h eq) (add 801 (c181 s h eq) (add 810 (c18 s h eq) (add 993 (c69 s h eq) (add 990 (c66 s h eq) (add 813 (c21 s h eq) (add 846 (c30 s h eq) (add 849 (c33 s h eq) (add 789 (c16 s h eq) (add 825 (c24 s h eq) (add 987 (c63 s h eq) (add 891 (c40 s h eq) (add 898 (c44 s h eq) (add 901 (c46 s h eq) (add 904 (c47 s h eq) (add 1033 (c76 s h eq) (add 907 (c48 s h eq) (add 1036 (c77 s h eq) (add 910 (c49 s h eq) (add 1039 (c78 s h eq) (add 916 (c50 s h eq) (add 919 (c51 s h eq) (add 922 (c52 s h eq) (add 1060 (c79 s h eq) (add 1063 (c80 s h eq) (add 937 (c53 s h eq) (add 1066 (c81 s h eq) (add 811 (c19 s h eq) (add 940 (c54 s h eq) (add 2350 (c101 s h eq) (add 814 (c22 s h eq) (add 943 (c55 s h eq) (add 946 (c56 s h eq) (add 1081 (c82 s h eq) (add 826 (c25 s h eq) (add 1084 (c83 s h eq) (add 1087 (c84 s h eq) (add 832 (c27 s h eq) (add 835 (c28 s h eq) (add 2374 (c103 s h eq) (add 838 (c29 s h eq) (add 970 (c58 s h eq) (add 847 (c31 s h eq) (add 976 (c60 s h eq) (add 979 (c61 s h eq) (add 2518 (c107 s h eq) (add 853 (c35 s h eq) (add 982 (c62 s h eq) (add 856 (c36 s h eq) (add 859 (c37 s h eq) (add 988 (c64 s h eq) (add 862 (c38 s h eq) (add 991 (c67 s h eq) (add 997 (c70 s h eq) (add 1000 (c71 s h eq) (add 1003 (c72 s h eq) (add 883 (c39 s h eq) (add 1012 (c73 s h eq) (add 2422 (c105 s h eq) (add 1018 (c75 s h eq) (add 1015 (c74 s h eq) (add 892 (c41 s h eq) (add 894 (c108 s h eq) (add 790 (c109 s h eq) (add 807 (c182 s h eq) (add 843 (c1 s h) (add 802 (c140 s h eq) (add 844 (c141 s h eq) (add 850 (c142 s h eq) (add 875 (c179 s h eq) (add 874 (c128 s h eq) (add 880 (c129 s h eq) (add 886 (c130 s h eq) (add 895 (c131 s h eq) (add 808 (c149 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^808 ||| 2^873) 0 := propagate (add 2435 (c106 s h eq) (add 791 (c17 s h eq) (add 812 (c20 s h eq) (add 2351 (c102 s h eq) (add 899 (c45 s h eq) (add 815 (c23 s h eq) (add 827 (c26 s h eq) (add 971 (c59 s h eq) (add 2387 (c104 s h eq) (add 848 (c32 s h eq) (add 992 (c68 s h eq) (add 851 (c34 s h eq) (add 989 (c65 s h eq) (add 893 (c42 s h eq) (add 896 (c153 s h eq) (add 875 (c152 s h eq) (add 803 (c151 s h eq) (add 809 (c143 s h eq) (add 845 (c159 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^844 ||| 2^873) 0 := propagate (add 2435 (c106 s h eq) (add 791 (c17 s h eq) (add 812 (c20 s h eq) (add 2351 (c102 s h eq) (add 899 (c45 s h eq) (add 815 (c23 s h eq) (add 827 (c26 s h eq) (add 971 (c59 s h eq) (add 2387 (c104 s h eq) (add 848 (c32 s h eq) (add 992 (c68 s h eq) (add 851 (c34 s h eq) (add 989 (c65 s h eq) (add 893 (c42 s h eq) (add 896 (c153 s h eq) (add 875 (c152 s h eq) (add 803 (c151 s h eq) (add 845 (c123 s h eq) (add 809 (c156 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^873) 0 := propagate (add 898 (c44 s h eq) (add 901 (c46 s h eq) (add 904 (c47 s h eq) (add 1033 (c76 s h eq) (add 907 (c48 s h eq) (add 1036 (c77 s h eq) (add 910 (c49 s h eq) (add 1039 (c78 s h eq) (add 916 (c50 s h eq) (add 919 (c51 s h eq) (add 922 (c52 s h eq) (add 1060 (c79 s h eq) (add 1063 (c80 s h eq) (add 937 (c53 s h eq) (add 1066 (c81 s h eq) (add 811 (c19 s h eq) (add 940 (c54 s h eq) (add 2350 (c101 s h eq) (add 814 (c22 s h eq) (add 943 (c55 s h eq) (add 946 (c56 s h eq) (add 1081 (c82 s h eq) (add 826 (c25 s h eq) (add 1084 (c83 s h eq) (add 1087 (c84 s h eq) (add 832 (c27 s h eq) (add 835 (c28 s h eq) (add 2374 (c103 s h eq) (add 838 (c29 s h eq) (add 970 (c58 s h eq) (add 847 (c31 s h eq) (add 976 (c60 s h eq) (add 979 (c61 s h eq) (add 2518 (c107 s h eq) (add 853 (c35 s h eq) (add 982 (c62 s h eq) (add 856 (c36 s h eq) (add 859 (c37 s h eq) (add 988 (c64 s h eq) (add 862 (c38 s h eq) (add 991 (c67 s h eq) (add 997 (c70 s h eq) (add 1000 (c71 s h eq) (add 1003 (c72 s h eq) (add 883 (c39 s h eq) (add 1012 (c73 s h eq) (add 2422 (c105 s h eq) (add 1018 (c75 s h eq) (add 1015 (c74 s h eq) (add 892 (c41 s h eq) (add 2435 (c106 s h eq) (add 791 (c17 s h eq) (add 812 (c20 s h eq) (add 2351 (c102 s h eq) (add 899 (c45 s h eq) (add 815 (c23 s h eq) (add 827 (c26 s h eq) (add 971 (c59 s h eq) (add 2387 (c104 s h eq) (add 848 (c32 s h eq) (add 992 (c68 s h eq) (add 851 (c34 s h eq) (add 989 (c65 s h eq) (add 893 (c42 s h eq) (add 803 (c151 s h eq) (add 875 (c152 s h eq) (add 896 (c153 s h eq) (add 790 (c154 s h eq) (add 802 (c155 s h eq) (add 874 (c157 s h eq) (add 895 (c158 s h eq) (add 880 (c160 s h eq) (add 886 (c161 s h eq) (add 808 (c184 s h eq) (add 844 (c185 s h eq) (add 850 (c2 s h) (add 845 (c124 s h eq) (add 809 (c144 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^1557) 0 := propagate (add 873 (c186 s h eq) (add 0 (c183 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^1737) 0 := propagate (add 469 (c168 s h eq) (add 0 (c180 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^894) 0 := propagate (add 1557 (c187 s h eq) (add 1569 (c85 s h eq) (add 1575 (c86 s h eq) (add 1578 (c87 s h eq) (add 2349 (c100 s h eq) (add 1581 (c88 s h eq) (add 1593 (c89 s h eq) (add 1599 (c90 s h eq) (add 1602 (c91 s h eq) (add 1605 (c92 s h eq) (add 1989 (c98 s h eq) (add 1737 (c188 s h eq) (add 1743 (c95 s h eq) (add 1746 (c96 s h eq) (add 1749 (c97 s h eq) (add 1641 (c93 s h eq) (add 1647 (c94 s h eq) (add 2037 (c99 s h eq) (add 1650 (c162 s h eq) (add 1653 (c163 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) 0 (2^790) := propagate (add 873 (c186 s h eq) (add 897 (c43 s h eq) (add 2349 (c100 s h eq) (add 969 (c57 s h eq) (add 801 (c181 s h eq) (add 810 (c18 s h eq) (add 993 (c69 s h eq) (add 990 (c66 s h eq) (add 813 (c21 s h eq) (add 846 (c30 s h eq) (add 849 (c33 s h eq) (add 789 (c16 s h eq) (add 825 (c24 s h eq) (add 987 (c63 s h eq) (add 891 (c40 s h eq) (add 894 (c189 s h eq) (add 898 (c44 s h eq) (add 901 (c46 s h eq) (add 904 (c47 s h eq) (add 1033 (c76 s h eq) (add 907 (c48 s h eq) (add 1036 (c77 s h eq) (add 910 (c49 s h eq) (add 1039 (c78 s h eq) (add 916 (c50 s h eq) (add 919 (c51 s h eq) (add 922 (c52 s h eq) (add 1060 (c79 s h eq) (add 1063 (c80 s h eq) (add 937 (c53 s h eq) (add 1066 (c81 s h eq) (add 811 (c19 s h eq) (add 940 (c54 s h eq) (add 2350 (c101 s h eq) (add 814 (c22 s h eq) (add 943 (c55 s h eq) (add 946 (c56 s h eq) (add 1081 (c82 s h eq) (add 826 (c25 s h eq) (add 1084 (c83 s h eq) (add 1087 (c84 s h eq) (add 832 (c27 s h eq) (add 835 (c28 s h eq) (add 2374 (c103 s h eq) (add 838 (c29 s h eq) (add 970 (c58 s h eq) (add 847 (c31 s h eq) (add 976 (c60 s h eq) (add 979 (c61 s h eq) (add 2518 (c107 s h eq) (add 853 (c35 s h eq) (add 982 (c62 s h eq) (add 856 (c36 s h eq) (add 859 (c37 s h eq) (add 988 (c64 s h eq) (add 862 (c38 s h eq) (add 991 (c67 s h eq) (add 997 (c70 s h eq) (add 1000 (c71 s h eq) (add 1003 (c72 s h eq) (add 883 (c39 s h eq) (add 1012 (c73 s h eq) (add 2422 (c105 s h eq) (add 1018 (c75 s h eq) (add 1015 (c74 s h eq) (add 892 (c41 s h eq) (add 807 (c182 s h eq) (add 843 (c1 s h) (add 802 (c140 s h eq) (add 844 (c141 s h eq) (add 850 (c142 s h eq) (add 875 (c179 s h eq) (add 874 (c128 s h eq) (add 880 (c129 s h eq) (add 886 (c130 s h eq) (add 895 (c131 s h eq) (add 808 (c149 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^807) 0 := propagate (add 790 (c190 s h eq) (add 0 (c117 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^843) 0 := propagate (add 790 (c190 s h eq) (add 0 (c139 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) 0 0 := propagate (add 843 (c192 s h eq) (add 807 (c191 s h eq) (add 891 (c40 s h eq) (add 987 (c63 s h eq) (add 825 (c24 s h eq) (add 789 (c16 s h eq) (add 849 (c33 s h eq) (add 846 (c30 s h eq) (add 813 (c21 s h eq) (add 990 (c66 s h eq) (add 993 (c69 s h eq) (add 810 (c18 s h eq) (add 801 (c181 s h eq) (add 969 (c57 s h eq) (add 894 (c189 s h eq) (add 2349 (c100 s h eq) (add 897 (c43 s h eq) (add 873 (c186 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
theorem close : False := c193 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch9x52
