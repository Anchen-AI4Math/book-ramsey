module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch22x3
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 22) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 34220128)
include s h in
private theorem c0 : Cut (present s) 0 49642240962812546420369850215975188079667719673745479432742029915409348686477234337036966229303915208189789039084354557187414859907642918471217343460921283843946461763479416185941006445817746039664041879642806908092416 := fullCut s h 0 0 (by decide +kernel)
include s h in
private theorem c1 : Cut (present s) 0 45989508570402050432858795376940226745966178888417400667438921004651918131695733122020055882751625630745556395273873222626557592501097084065297951406246883079262900280545346117031696427155553324175774195039344509491085312 := fullCut s h 0 1 (by decide +kernel)
include s h in
private theorem c2 : Cut (present s) 0 370149356159286270792328465718827213353121673289851627847085525161291272019879662294659805782019944439329461958752933516044240874841273604749640299341597668079796830230410469774011483856261935027805654055816816130879702171648 := fullCut s h 0 2 (by decide +kernel)
include s h in
private theorem c3 : Cut (present s) 0 (2^989 ||| 2^987 ||| 2^893 ||| 2^891 ||| 2^845 ||| 2^843 ||| 2^809 ||| 2^807 ||| 2^803 ||| 2^801) := twoCut s h 1 0 2 (by decide +kernel)
include s h in
private theorem c4 : Cut (present s) 0 36199139703456510856853660530340609196401642582979301704484913554738943642963474600734621470289991137765895829828191011169313546851341484862821340489359945314371197958747929243760031363499790400565757807183123293458654379940803450383997328662428316874300880935767762677312005584963282900673390830150387723327775911566305020999682966604463102804642505710550211906547232726378679257875139036123651867334681822346435554499265726772067851918358287580778560320798993287304158432896819706946246783424318757138732555385515221729673216 := fullCut s h 2 0 (by decide +kernel)
include s h in
private theorem c5 : Cut (present s) 0 72398279406913021713707321060681218392803285165958433798311268858880429336044191948339986427997157042685266779349780483935803572461536940129023364994308704587783453315781742936309829862698599718151544252022956019194688290155133166081340203715241170755890598984621213352075543845960910722322318395400599867423033639041751468554382937270007604460378715274594341425048193497986824525008769020381893891667699423038779097660300547344716034438577313668770675175364200404246523591835751864396245276102914597687501049144759019506761728 := fullCut s h 2 1 (by decide +kernel)
include s h in
private theorem c6 : Cut (present s) 0 179556326026866590002529234870118883928626427051551417632038580533845817891226789452302704990148880315121489122341697002968619345128443481586716273032553938781971562633232991493817631696834380477619520370239261078311238598360830228993281937767883973954241371874032530238971674558503600766816898179694783881486105750819502248996241425423405528787513303848437427322561074130341528082090177043739511706494580021367848283053441195270652684193277333168945590200655333900397283524206271918369104085604543063370365234352799893114858287005968932393078662748962816 := fullCut s h 2 2 (by decide +kernel)
include s h eq in
private theorem c7 : Cut (present s) (2^441) 0 := oneCut s h eq 441 5202 (by decide +kernel)
include s h eq in
private theorem c8 : Cut (present s) (2^450) 0 := oneCut s h eq 450 5142 (by decide +kernel)
include s h eq in
private theorem c9 : Cut (present s) (2^459) 0 := oneCut s h eq 459 5272 (by decide +kernel)
include s h eq in
private theorem c10 : Cut (present s) (2^462) 0 := oneCut s h eq 462 5138 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^468) 0 := oneCut s h eq 468 4252 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^495) 0 := oneCut s h eq 495 4178 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^498) 0 := oneCut s h eq 498 5284 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^507) 0 := oneCut s h eq 507 4178 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^516) 0 := oneCut s h eq 516 4178 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^534) 0 := oneCut s h eq 534 5394 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^536) 0 := oneCut s h eq 536 5394 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^540) 0 := oneCut s h eq 540 5164 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^541) 0 := oneCut s h eq 541 5164 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^542) 0 := oneCut s h eq 542 5164 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^543) 0 := oneCut s h eq 543 5157 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^552) 0 := oneCut s h eq 552 5148 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^553) 0 := oneCut s h eq 553 5148 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^554) 0 := oneCut s h eq 554 5148 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^558) 0 := oneCut s h eq 558 5146 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^564) 0 := oneCut s h eq 564 4156 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^585) 0 := oneCut s h eq 585 5123 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^591) 0 := oneCut s h eq 591 5253 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^594) 0 := oneCut s h eq 594 5442 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^606) 0 := oneCut s h eq 606 5202 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^612) 0 := oneCut s h eq 612 5132 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^627) 0 := oneCut s h eq 627 5187 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^628) 0 := oneCut s h eq 628 5187 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^629) 0 := oneCut s h eq 629 5187 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^630) 0 := oneCut s h eq 630 4178 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^631) 0 := oneCut s h eq 631 4178 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^632) 0 := oneCut s h eq 632 4178 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^633) 0 := oneCut s h eq 633 4178 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^648) 0 := oneCut s h eq 648 5146 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^649) 0 := oneCut s h eq 649 5146 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^650) 0 := oneCut s h eq 650 5146 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^654) 0 := oneCut s h eq 654 4178 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^660) 0 := oneCut s h eq 660 4252 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^675) 0 := oneCut s h eq 675 1025 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^676) 0 := oneCut s h eq 676 1025 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^677) 0 := oneCut s h eq 677 1025 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^678) 0 := oneCut s h eq 678 5187 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^679) 0 := oneCut s h eq 679 5187 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^680) 0 := oneCut s h eq 680 5187 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^681) 0 := oneCut s h eq 681 4195 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^684) 0 := oneCut s h eq 684 5157 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^685) 0 := oneCut s h eq 685 5157 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^686) 0 := oneCut s h eq 686 5157 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^687) 0 := oneCut s h eq 687 4197 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^699) 0 := oneCut s h eq 699 1025 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^708) 0 := oneCut s h eq 708 4268 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^723) 0 := oneCut s h eq 723 1025 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^724) 0 := oneCut s h eq 724 1025 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^725) 0 := oneCut s h eq 725 1025 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^727) 0 := oneCut s h eq 727 4178 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^733) 0 := oneCut s h eq 733 4212 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^746) 0 := oneCut s h eq 746 4216 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^801) 0 := oneCut s h eq 801 258 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^803) 0 := oneCut s h eq 803 258 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^807) 0 := oneCut s h eq 807 4178 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^809) 0 := oneCut s h eq 809 4178 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^891) 0 := oneCut s h eq 891 4178 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^893) 0 := oneCut s h eq 893 4178 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 4178 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 4178 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^1577) 0 := oneCut s h eq 1577 4178 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 5148 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 5148 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^1580) 0 := oneCut s h eq 1580 5148 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 5202 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 5202 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^1595) 0 := oneCut s h eq 1595 5202 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 5146 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 5146 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^1604) 0 := oneCut s h eq 1604 5146 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^1605) 0 := oneCut s h eq 1605 5202 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^1606) 0 := oneCut s h eq 1606 5202 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^1607) 0 := oneCut s h eq 1607 5202 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^1613) 0 := oneCut s h eq 1613 5144 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^1616) 0 := oneCut s h eq 1616 4634 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^1619) 0 := oneCut s h eq 1619 4634 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^1622) 0 := oneCut s h eq 1622 4636 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^1625) 0 := oneCut s h eq 1625 4636 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^1628) 0 := oneCut s h eq 1628 4126 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^1641) 0 := oneCut s h eq 1641 5217 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^1642) 0 := oneCut s h eq 1642 5217 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^1643) 0 := oneCut s h eq 1643 5217 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 4178 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 4178 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^1649) 0 := oneCut s h eq 1649 4178 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^1653) 0 := oneCut s h eq 1653 1056 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^1654) 0 := oneCut s h eq 1654 1056 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^1655) 0 := oneCut s h eq 1655 1056 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^1661) 0 := oneCut s h eq 1661 4178 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^1670) 0 := oneCut s h eq 1670 4178 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^1673) 0 := oneCut s h eq 1673 4141 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^1676) 0 := oneCut s h eq 1676 5148 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^1688) 0 := oneCut s h eq 1688 5202 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^1691) 0 := oneCut s h eq 1691 5202 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^1694) 0 := oneCut s h eq 1694 5164 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^1697) 0 := oneCut s h eq 1697 1056 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 1088 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 1088 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^1739) 0 := oneCut s h eq 1739 1088 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^1743) 0 := oneCut s h eq 1743 5217 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^1744) 0 := oneCut s h eq 1744 5217 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^1745) 0 := oneCut s h eq 1745 5217 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^1746) 0 := oneCut s h eq 1746 5202 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^1747) 0 := oneCut s h eq 1747 5202 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^1748) 0 := oneCut s h eq 1748 5202 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 1088 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 1088 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^1751) 0 := oneCut s h eq 1751 1088 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^1760) 0 := oneCut s h eq 1760 5202 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^1763) 0 := oneCut s h eq 1763 1088 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^1766) 0 := oneCut s h eq 1766 5644 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^1772) 0 := oneCut s h eq 1772 5202 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^1781) 0 := oneCut s h eq 1781 5202 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^1784) 0 := oneCut s h eq 1784 4178 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^1787) 0 := oneCut s h eq 1787 4178 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^1829) 0 := oneCut s h eq 1829 5153 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^1832) 0 := oneCut s h eq 1832 5202 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^1835) 0 := oneCut s h eq 1835 4195 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^1838) 0 := oneCut s h eq 1838 5220 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^1841) 0 := oneCut s h eq 1841 4197 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^533 ||| 2^987) 0 := pairCut s h eq 987 533 341906754 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^533 ||| 2^989) 0 := pairCut s h eq 989 533 341906754 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^532 ||| 2^533) 0 := pairCut s h eq 532 533 67179681 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^533 ||| 2^637) 0 := pairCut s h eq 637 533 75503649 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^447 ||| 2^533) 0 := pairCut s h eq 447 533 75504769 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^531 ||| 2^533) 0 := pairCut s h eq 531 533 67180705 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^533 ||| 2^537) 0 := pairCut s h eq 537 533 67180705 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^533 ||| 2^636) 0 := pairCut s h eq 636 533 142612513 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^533 ||| 2^639) 0 := pairCut s h eq 639 533 67181697 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^533 ||| 2^721) 0 := pairCut s h eq 721 533 142613505 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^843 ||| 2^1557) 0 := pairCut s h eq 1557 843 471340128 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^843 ||| 2^1569) 0 := pairCut s h eq 1569 843 370678808 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^843 ||| 2^1581) 0 := pairCut s h eq 1581 843 67640344 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^843 ||| 2^1599) 0 := pairCut s h eq 1599 843 370678808 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^843 ||| 2^1650) 0 := pairCut s h eq 1650 843 83891236 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^845 ||| 2^1571) 0 := pairCut s h eq 1571 845 404364312 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^845 ||| 2^1652) 0 := pairCut s h eq 1652 845 83891236 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^533 ||| 2^1667) 0 := pairCut s h eq 1667 533 69213217 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^845 ||| 2^1757) 0 := pairCut s h eq 1757 845 201333010 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^489 ||| 2^845) 0 := pairCut s h eq 489 845 67180568 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^555 ||| 2^845) 0 := pairCut s h eq 555 845 1572888 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^603 ||| 2^845) 0 := pairCut s h eq 603 845 67180818 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^651 ||| 2^845) 0 := pairCut s h eq 651 845 1572888 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^535 ||| 2^1581) 0 := pairCut s h eq 1581 535 342889996 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^845 ||| 2^1650) 0 := pairCut s h eq 1650 845 83891236 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^535 ||| 2^987) 0 := pairCut s h eq 987 535 340923457 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^510 ||| 2^533 ||| 2^535) 0 := manyCut s h eq {510,533,535} {5} {0} 0 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^535 ||| 2^537) 0 := pairCut s h eq 537 535 1179666 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^535 ||| 2^696) 0 := pairCut s h eq 696 535 142611461 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^535 ||| 2^702) 0 := pairCut s h eq 702 535 275910770 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^535 ||| 2^720) 0 := pairCut s h eq 720 535 275910770 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^697 ||| 2^1664) 0 := pairCut s h eq 1664 697 167778309 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^489 ||| 2^697) 0 := pairCut s h eq 489 697 341906435 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^510 ||| 2^697) 0 := pairCut s h eq 510 697 8913032 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^537 ||| 2^697) 0 := pairCut s h eq 537 697 75502595 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^555 ||| 2^697) 0 := pairCut s h eq 555 697 8913032 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^603 ||| 2^697) 0 := pairCut s h eq 603 697 8913032 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^651 ||| 2^697) 0 := pairCut s h eq 651 697 8913032 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^696 ||| 2^697) 0 := pairCut s h eq 696 697 6291552 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^697 ||| 2^702) 0 := pairCut s h eq 702 697 6291552 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^697 ||| 2^720) 0 := pairCut s h eq 720 697 6291552 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^532 ||| 2^638) 0 := pairCut s h eq 532 638 75502625 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^637 ||| 2^638) 0 := pairCut s h eq 637 638 5242960 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^638 ||| 2^721) 0 := pairCut s h eq 721 638 5242960 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^447 ||| 2^638) 0 := pairCut s h eq 447 638 8650884 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^531 ||| 2^638) 0 := pairCut s h eq 531 638 142611489 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^537 ||| 2^638) 0 := pairCut s h eq 537 638 340923395 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^535 ||| 2^989) 0 := pairCut s h eq 989 535 340923457 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^636 ||| 2^638) 0 := pairCut s h eq 636 638 5242960 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^638 ||| 2^639) 0 := pairCut s h eq 639 638 5242960 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^510 ||| 2^1570) 0 := pairCut s h eq 1570 510 75502672 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^510 ||| 2^1569) 0 := pairCut s h eq 1569 510 201331792 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^1557 ||| 2^1558) 0 := pairCut s h eq 1558 1557 275779696 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^1557 ||| 2^1600) 0 := pairCut s h eq 1600 1557 100672632 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^1557 ||| 2^1651) 0 := pairCut s h eq 1651 1557 100670560 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^1558 ||| 2^1599) 0 := pairCut s h eq 1558 1599 167777376 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^1599 ||| 2^1600) 0 := pairCut s h eq 1600 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^1559 ||| 2^1599) 0 := pairCut s h eq 1559 1599 167777376 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^1599 ||| 2^1601) 0 := pairCut s h eq 1601 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^510 ||| 2^535 ||| 2^1651 ||| 2^1664) 0 := manyCut s h eq {510,535,1651,1664} {1,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^510 ||| 2^535 ||| 2^1651 ||| 2^1667) 0 := manyCut s h eq {510,535,1651,1667} {1,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^1599 ||| 2^1685) 0 := pairCut s h eq 1685 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^1599 ||| 2^1769) 0 := pairCut s h eq 1769 1599 336401933 (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^1599 ||| 2^1790) 0 := pairCut s h eq 1790 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^1599 ||| 2^1793) 0 := pairCut s h eq 1793 1599 34603536 (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^698 ||| 2^845) 0 := pairCut s h eq 845 698 471340306 (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) (2^697 ||| 2^698) 0 := pairCut s h eq 697 698 6291552 (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^698 ||| 2^721) 0 := pairCut s h eq 721 698 6291552 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^510 ||| 2^698) 0 := pairCut s h eq 510 698 8913032 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^532 ||| 2^987) 0 := pairCut s h eq 987 532 341906754 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^532 ||| 2^989) 0 := pairCut s h eq 989 532 341906754 (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^696 ||| 2^698) 0 := pairCut s h eq 696 698 6291552 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^447 ||| 2^637) 0 := pairCut s h eq 447 637 8650884 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^489 ||| 2^637) 0 := pairCut s h eq 489 637 75502595 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^531 ||| 2^637) 0 := pairCut s h eq 531 637 142611489 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^537 ||| 2^637) 0 := pairCut s h eq 537 637 340923395 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^555 ||| 2^637) 0 := pairCut s h eq 555 637 337384489 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^603 ||| 2^698) 0 := pairCut s h eq 603 698 8913032 (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^636 ||| 2^637) 0 := pairCut s h eq 636 637 5242960 (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^637 ||| 2^639) 0 := pairCut s h eq 639 637 5242960 (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^637 ||| 2^651) 0 := pairCut s h eq 651 637 5242960 (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^698 ||| 2^702) 0 := pairCut s h eq 702 698 6291552 (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) (2^637 ||| 2^720) 0 := pairCut s h eq 720 637 5242960 (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^532 ||| 2^722) 0 := pairCut s h eq 532 722 75504641 (by decide +kernel)
include s h eq in
private theorem c215 : Cut (present s) (2^535 ||| 2^722) 0 := pairCut s h eq 535 722 275910770 (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^637 ||| 2^722) 0 := pairCut s h eq 637 722 5242960 (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^697 ||| 2^722) 0 := pairCut s h eq 697 722 6291552 (by decide +kernel)
include s h eq in
private theorem c218 : Cut (present s) (2^721 ||| 2^722) 0 := pairCut s h eq 721 722 5242960 (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) (2^721) (2^722 ||| 2^533) := propagate (add 677 (c46 s h eq) (add 746 (c62 s h eq) (add 680 (c49 s h eq) (add 650 (c41 s h eq) (add 554 (c24 s h eq) (add 686 (c53 s h eq) (add 725 (c59 s h eq) (add 629 (c34 s h eq) (add 632 (c37 s h eq) (add 536 (c17 s h eq) (add 542 (c20 s h eq) (add 638 (c174 s h eq) (add 698 (c198 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^637) (2^722 ||| 2^533 ||| 2^510) := propagate (add 677 (c46 s h eq) (add 746 (c62 s h eq) (add 680 (c49 s h eq) (add 650 (c41 s h eq) (add 554 (c24 s h eq) (add 686 (c53 s h eq) (add 725 (c59 s h eq) (add 629 (c34 s h eq) (add 632 (c37 s h eq) (add 536 (c17 s h eq) (add 542 (c20 s h eq) (add 516 (c15 s h eq) (add 648 (c39 s h eq) (add 654 (c42 s h eq) (add 660 (c43 s h eq) (add 534 (c16 s h eq) (add 540 (c18 s h eq) (add 543 (c21 s h eq) (add 675 (c44 s h eq) (add 678 (c47 s h eq) (add 552 (c22 s h eq) (add 681 (c50 s h eq) (add 684 (c51 s h eq) (add 558 (c25 s h eq) (add 687 (c54 s h eq) (add 564 (c26 s h eq) (add 441 (c7 s h eq) (add 699 (c55 s h eq) (add 450 (c8 s h eq) (add 708 (c56 s h eq) (add 585 (c27 s h eq) (add 459 (c9 s h eq) (add 462 (c10 s h eq) (add 591 (c28 s h eq) (add 594 (c29 s h eq) (add 723 (c57 s h eq) (add 468 (c11 s h eq) (add 606 (c30 s h eq) (add 612 (c31 s h eq) (add 495 (c12 s h eq) (add 498 (c13 s h eq) (add 627 (c32 s h eq) (add 630 (c35 s h eq) (add 633 (c38 s h eq) (add 507 (c14 s h eq) (add 638 (c173 s h eq) (add 447 (c203 s h eq) (add 489 (c204 s h eq) (add 531 (c205 s h eq) (add 537 (c206 s h eq) (add 555 (c207 s h eq) (add 636 (c209 s h eq) (add 639 (c210 s h eq) (add 651 (c211 s h eq) (add 720 (c213 s h eq) (add 698 (c2 s h) (add 696 (c202 s h eq) (add 603 (c208 s h eq) (add 702 (c212 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^532) (2^845 ||| 2^843) := propagate (add 801 (c63 s h eq) (add 803 (c64 s h eq) (add 807 (c65 s h eq) (add 809 (c66 s h eq) (add 893 (c68 s h eq) (add 891 (c67 s h eq) (add 987 (c200 s h eq) (add 989 (c201 s h eq) (add 0 (c3 s h) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^637) (2^533 ||| 2^510) := propagate (add 722 (c216 s h eq) (add 0 (c220 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) (2^721) (2^533) := propagate (add 722 (c218 s h eq) (add 0 (c219 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) (2^535) (2^845 ||| 2^843) := propagate (add 801 (c63 s h eq) (add 803 (c64 s h eq) (add 807 (c65 s h eq) (add 809 (c66 s h eq) (add 893 (c68 s h eq) (add 891 (c67 s h eq) (add 987 (c156 s h eq) (add 989 (c178 s h eq) (add 0 (c3 s h) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) (2^637) (2^533) := propagate (add 677 (c46 s h eq) (add 746 (c62 s h eq) (add 680 (c49 s h eq) (add 650 (c41 s h eq) (add 554 (c24 s h eq) (add 686 (c53 s h eq) (add 725 (c59 s h eq) (add 629 (c34 s h eq) (add 632 (c37 s h eq) (add 536 (c17 s h eq) (add 542 (c20 s h eq) (add 638 (c173 s h eq) (add 722 (c216 s h eq) (add 510 (c222 s h eq) (add 698 (c2 s h) (add 0 (c199 s h eq) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^843) (2^1599) := propagate (add 1602 (c78 s h eq) (add 1605 (c81 s h eq) (add 1575 (c69 s h eq) (add 1737 (c107 s h eq) (add 1641 (c90 s h eq) (add 1578 (c72 s h eq) (add 1743 (c110 s h eq) (add 1647 (c93 s h eq) (add 1746 (c113 s h eq) (add 1749 (c116 s h eq) (add 1653 (c96 s h eq) (add 1593 (c75 s h eq) (add 1557 (c141 s h eq) (add 1569 (c142 s h eq) (add 1581 (c143 s h eq) (add 1650 (c145 s h eq) (add 0 (c4 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^637) 0 := propagate (add 533 (c134 s h eq) (add 0 (c225 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^638 ||| 2^697) 0 := propagate (add 516 (c15 s h eq) (add 648 (c39 s h eq) (add 654 (c42 s h eq) (add 660 (c43 s h eq) (add 534 (c16 s h eq) (add 540 (c18 s h eq) (add 543 (c21 s h eq) (add 675 (c44 s h eq) (add 678 (c47 s h eq) (add 552 (c22 s h eq) (add 681 (c50 s h eq) (add 684 (c51 s h eq) (add 558 (c25 s h eq) (add 687 (c54 s h eq) (add 564 (c26 s h eq) (add 441 (c7 s h eq) (add 699 (c55 s h eq) (add 450 (c8 s h eq) (add 708 (c56 s h eq) (add 585 (c27 s h eq) (add 459 (c9 s h eq) (add 462 (c10 s h eq) (add 591 (c28 s h eq) (add 594 (c29 s h eq) (add 723 (c57 s h eq) (add 468 (c11 s h eq) (add 606 (c30 s h eq) (add 612 (c31 s h eq) (add 495 (c12 s h eq) (add 498 (c13 s h eq) (add 627 (c32 s h eq) (add 630 (c35 s h eq) (add 633 (c38 s h eq) (add 507 (c14 s h eq) (add 720 (c171 s h eq) (add 702 (c170 s h eq) (add 696 (c169 s h eq) (add 651 (c168 s h eq) (add 603 (c167 s h eq) (add 555 (c166 s h eq) (add 537 (c165 s h eq) (add 510 (c164 s h eq) (add 489 (c163 s h eq) (add 447 (c175 s h eq) (add 531 (c176 s h eq) (add 636 (c179 s h eq) (add 639 (c180 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^533) (2^845 ||| 2^843) := propagate (add 801 (c63 s h eq) (add 803 (c64 s h eq) (add 807 (c65 s h eq) (add 809 (c66 s h eq) (add 893 (c68 s h eq) (add 891 (c67 s h eq) (add 987 (c131 s h eq) (add 989 (c132 s h eq) (add 0 (c3 s h) (nil (present s))))))))))) (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) 0 (2^845 ||| 2^843) := propagate (add 542 (c20 s h eq) (add 536 (c17 s h eq) (add 632 (c37 s h eq) (add 629 (c34 s h eq) (add 725 (c59 s h eq) (add 686 (c53 s h eq) (add 554 (c24 s h eq) (add 650 (c41 s h eq) (add 680 (c49 s h eq) (add 746 (c62 s h eq) (add 677 (c46 s h eq) (add 541 (c19 s h eq) (add 733 (c61 s h eq) (add 631 (c36 s h eq) (add 727 (c60 s h eq) (add 628 (c33 s h eq) (add 724 (c58 s h eq) (add 637 (c227 s h eq) (add 685 (c52 s h eq) (add 553 (c23 s h eq) (add 649 (c40 s h eq) (add 679 (c48 s h eq) (add 676 (c45 s h eq) (add 532 (c221 s h eq) (add 535 (c224 s h eq) (add 533 (c229 s h eq) (add 721 (c223 s h eq) (add 697 (c1 s h) (add 698 (c197 s h eq) (add 722 (c217 s h eq) (add 638 (c228 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c231 : Cut (present s) (2^638) (2^1599 ||| 2^721) := propagate (add 676 (c45 s h eq) (add 679 (c48 s h eq) (add 649 (c40 s h eq) (add 553 (c23 s h eq) (add 685 (c52 s h eq) (add 637 (c227 s h eq) (add 724 (c58 s h eq) (add 628 (c33 s h eq) (add 727 (c60 s h eq) (add 631 (c36 s h eq) (add 733 (c61 s h eq) (add 541 (c19 s h eq) (add 516 (c15 s h eq) (add 648 (c39 s h eq) (add 654 (c42 s h eq) (add 660 (c43 s h eq) (add 534 (c16 s h eq) (add 540 (c18 s h eq) (add 543 (c21 s h eq) (add 675 (c44 s h eq) (add 678 (c47 s h eq) (add 552 (c22 s h eq) (add 681 (c50 s h eq) (add 684 (c51 s h eq) (add 558 (c25 s h eq) (add 687 (c54 s h eq) (add 564 (c26 s h eq) (add 441 (c7 s h eq) (add 699 (c55 s h eq) (add 450 (c8 s h eq) (add 708 (c56 s h eq) (add 585 (c27 s h eq) (add 459 (c9 s h eq) (add 462 (c10 s h eq) (add 591 (c28 s h eq) (add 594 (c29 s h eq) (add 723 (c57 s h eq) (add 468 (c11 s h eq) (add 606 (c30 s h eq) (add 612 (c31 s h eq) (add 495 (c12 s h eq) (add 498 (c13 s h eq) (add 627 (c32 s h eq) (add 630 (c35 s h eq) (add 633 (c38 s h eq) (add 507 (c14 s h eq) (add 1602 (c78 s h eq) (add 1605 (c81 s h eq) (add 1575 (c69 s h eq) (add 1737 (c107 s h eq) (add 1641 (c90 s h eq) (add 1578 (c72 s h eq) (add 1743 (c110 s h eq) (add 1647 (c93 s h eq) (add 1746 (c113 s h eq) (add 1749 (c116 s h eq) (add 1653 (c96 s h eq) (add 1593 (c75 s h eq) (add 1603 (c79 s h eq) (add 1606 (c82 s h eq) (add 1576 (c70 s h eq) (add 1738 (c108 s h eq) (add 1642 (c91 s h eq) (add 1579 (c73 s h eq) (add 1744 (c111 s h eq) (add 1648 (c94 s h eq) (add 1747 (c114 s h eq) (add 1750 (c117 s h eq) (add 1654 (c97 s h eq) (add 1594 (c76 s h eq) (add 843 (c226 s h eq) (add 845 (c230 s h eq) (add 1650 (c155 s h eq) (add 651 (c153 s h eq) (add 603 (c152 s h eq) (add 555 (c151 s h eq) (add 489 (c150 s h eq) (add 532 (c172 s h eq) (add 447 (c175 s h eq) (add 531 (c176 s h eq) (add 537 (c177 s h eq) (add 636 (c179 s h eq) (add 639 (c180 s h eq) (add 697 (c228 s h eq) (add 535 (c1 s h) (add 1581 (c154 s h eq) (add 696 (c159 s h eq) (add 702 (c160 s h eq) (add 720 (c161 s h eq) (add 510 (c0 s h) (add 1570 (c181 s h eq) (add 1569 (c182 s h eq) (add 1557 (c4 s h) (add 1558 (c183 s h eq) (add 1600 (c184 s h eq) (add 1651 (c185 s h eq) (add 0 (c5 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c232 : Cut (present s) 0 (2^1599 ||| 2^533) := propagate (add 677 (c46 s h eq) (add 746 (c62 s h eq) (add 680 (c49 s h eq) (add 650 (c41 s h eq) (add 554 (c24 s h eq) (add 686 (c53 s h eq) (add 725 (c59 s h eq) (add 629 (c34 s h eq) (add 632 (c37 s h eq) (add 536 (c17 s h eq) (add 542 (c20 s h eq) (add 676 (c45 s h eq) (add 679 (c48 s h eq) (add 649 (c40 s h eq) (add 553 (c23 s h eq) (add 685 (c52 s h eq) (add 637 (c227 s h eq) (add 724 (c58 s h eq) (add 628 (c33 s h eq) (add 727 (c60 s h eq) (add 631 (c36 s h eq) (add 733 (c61 s h eq) (add 541 (c19 s h eq) (add 843 (c226 s h eq) (add 845 (c230 s h eq) (add 698 (c196 s h eq) (add 721 (c223 s h eq) (add 638 (c231 s h eq) (add 722 (c2 s h) (add 532 (c214 s h eq) (add 535 (c215 s h eq) (add 697 (c217 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^535) (2^1599) := propagate (add 516 (c15 s h eq) (add 648 (c39 s h eq) (add 654 (c42 s h eq) (add 660 (c43 s h eq) (add 534 (c16 s h eq) (add 540 (c18 s h eq) (add 543 (c21 s h eq) (add 675 (c44 s h eq) (add 678 (c47 s h eq) (add 552 (c22 s h eq) (add 681 (c50 s h eq) (add 684 (c51 s h eq) (add 558 (c25 s h eq) (add 687 (c54 s h eq) (add 564 (c26 s h eq) (add 441 (c7 s h eq) (add 699 (c55 s h eq) (add 450 (c8 s h eq) (add 708 (c56 s h eq) (add 585 (c27 s h eq) (add 459 (c9 s h eq) (add 462 (c10 s h eq) (add 591 (c28 s h eq) (add 594 (c29 s h eq) (add 723 (c57 s h eq) (add 468 (c11 s h eq) (add 606 (c30 s h eq) (add 612 (c31 s h eq) (add 495 (c12 s h eq) (add 498 (c13 s h eq) (add 627 (c32 s h eq) (add 630 (c35 s h eq) (add 633 (c38 s h eq) (add 507 (c14 s h eq) (add 533 (c232 s h eq) (add 639 (c139 s h eq) (add 636 (c138 s h eq) (add 537 (c137 s h eq) (add 531 (c136 s h eq) (add 447 (c135 s h eq) (add 843 (c226 s h eq) (add 845 (c230 s h eq) (add 651 (c153 s h eq) (add 603 (c152 s h eq) (add 555 (c151 s h eq) (add 489 (c150 s h eq) (add 510 (c157 s h eq) (add 696 (c159 s h eq) (add 702 (c160 s h eq) (add 720 (c161 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) 0 (2^1599) := propagate (add 676 (c45 s h eq) (add 679 (c48 s h eq) (add 649 (c40 s h eq) (add 553 (c23 s h eq) (add 685 (c52 s h eq) (add 637 (c227 s h eq) (add 724 (c58 s h eq) (add 628 (c33 s h eq) (add 727 (c60 s h eq) (add 631 (c36 s h eq) (add 733 (c61 s h eq) (add 541 (c19 s h eq) (add 516 (c15 s h eq) (add 648 (c39 s h eq) (add 654 (c42 s h eq) (add 660 (c43 s h eq) (add 534 (c16 s h eq) (add 540 (c18 s h eq) (add 543 (c21 s h eq) (add 675 (c44 s h eq) (add 678 (c47 s h eq) (add 552 (c22 s h eq) (add 681 (c50 s h eq) (add 684 (c51 s h eq) (add 558 (c25 s h eq) (add 687 (c54 s h eq) (add 564 (c26 s h eq) (add 441 (c7 s h eq) (add 699 (c55 s h eq) (add 450 (c8 s h eq) (add 708 (c56 s h eq) (add 585 (c27 s h eq) (add 459 (c9 s h eq) (add 462 (c10 s h eq) (add 591 (c28 s h eq) (add 594 (c29 s h eq) (add 723 (c57 s h eq) (add 468 (c11 s h eq) (add 606 (c30 s h eq) (add 612 (c31 s h eq) (add 495 (c12 s h eq) (add 498 (c13 s h eq) (add 627 (c32 s h eq) (add 630 (c35 s h eq) (add 633 (c38 s h eq) (add 507 (c14 s h eq) (add 843 (c226 s h eq) (add 845 (c230 s h eq) (add 489 (c150 s h eq) (add 555 (c151 s h eq) (add 603 (c152 s h eq) (add 651 (c153 s h eq) (add 533 (c232 s h eq) (add 532 (c133 s h eq) (add 447 (c135 s h eq) (add 531 (c136 s h eq) (add 537 (c137 s h eq) (add 636 (c138 s h eq) (add 639 (c139 s h eq) (add 721 (c140 s h eq) (add 535 (c233 s h eq) (add 697 (c1 s h) (add 510 (c164 s h eq) (add 696 (c169 s h eq) (add 702 (c170 s h eq) (add 720 (c171 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^843) 0 := propagate (add 1599 (c234 s h eq) (add 0 (c144 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) (2^1558) 0 := propagate (add 1599 (c234 s h eq) (add 0 (c186 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^1600) 0 := propagate (add 1599 (c234 s h eq) (add 0 (c187 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^1559) 0 := propagate (add 1599 (c234 s h eq) (add 0 (c188 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) (2^1601) 0 := propagate (add 1599 (c234 s h eq) (add 0 (c189 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c240 : Cut (present s) (2^1685) 0 := propagate (add 1599 (c234 s h eq) (add 0 (c192 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c241 : Cut (present s) (2^1769) 0 := propagate (add 1599 (c234 s h eq) (add 0 (c193 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c242 : Cut (present s) (2^1790) 0 := propagate (add 1599 (c234 s h eq) (add 0 (c194 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c243 : Cut (present s) (2^1793) 0 := propagate (add 1599 (c234 s h eq) (add 0 (c195 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c244 : Cut (present s) 0 (2^845) := propagate (add 843 (c235 s h eq) (add 0 (c230 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c245 : Cut (present s) (2^1571) 0 := propagate (add 845 (c244 s h eq) (add 0 (c146 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c246 : Cut (present s) (2^1652) 0 := propagate (add 845 (c244 s h eq) (add 0 (c147 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c247 : Cut (present s) (2^1757) 0 := propagate (add 845 (c244 s h eq) (add 0 (c149 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c248 : Cut (present s) (2^489) 0 := propagate (add 845 (c244 s h eq) (add 0 (c150 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c249 : Cut (present s) (2^555) 0 := propagate (add 845 (c244 s h eq) (add 0 (c151 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c250 : Cut (present s) (2^603) 0 := propagate (add 845 (c244 s h eq) (add 0 (c152 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c251 : Cut (present s) (2^651) 0 := propagate (add 845 (c244 s h eq) (add 0 (c153 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c252 : Cut (present s) (2^698) 0 := propagate (add 845 (c244 s h eq) (add 0 (c196 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c253 : Cut (present s) (2^533) 0 := propagate (add 1685 (c240 s h eq) (add 1793 (c243 s h eq) (add 1571 (c245 s h eq) (add 1670 (c100 s h eq) (add 1673 (c101 s h eq) (add 1676 (c102 s h eq) (add 1559 (c238 s h eq) (add 1601 (c239 s h eq) (add 1688 (c103 s h eq) (add 1691 (c104 s h eq) (add 1694 (c105 s h eq) (add 1697 (c106 s h eq) (add 1652 (c246 s h eq) (add 1829 (c126 s h eq) (add 1832 (c127 s h eq) (add 1577 (c71 s h eq) (add 1835 (c128 s h eq) (add 1580 (c74 s h eq) (add 1838 (c129 s h eq) (add 1841 (c130 s h eq) (add 1595 (c77 s h eq) (add 1757 (c247 s h eq) (add 1604 (c80 s h eq) (add 1607 (c83 s h eq) (add 1739 (c109 s h eq) (add 1613 (c84 s h eq) (add 1616 (c85 s h eq) (add 1745 (c112 s h eq) (add 1619 (c86 s h eq) (add 1748 (c115 s h eq) (add 1622 (c87 s h eq) (add 1751 (c118 s h eq) (add 1625 (c88 s h eq) (add 1628 (c89 s h eq) (add 1769 (c241 s h eq) (add 1760 (c119 s h eq) (add 1763 (c120 s h eq) (add 1766 (c121 s h eq) (add 1790 (c242 s h eq) (add 1643 (c92 s h eq) (add 1772 (c122 s h eq) (add 1649 (c95 s h eq) (add 1787 (c125 s h eq) (add 1781 (c123 s h eq) (add 1655 (c98 s h eq) (add 1784 (c124 s h eq) (add 1661 (c99 s h eq) (add 676 (c45 s h eq) (add 679 (c48 s h eq) (add 649 (c40 s h eq) (add 553 (c23 s h eq) (add 685 (c52 s h eq) (add 637 (c227 s h eq) (add 724 (c58 s h eq) (add 628 (c33 s h eq) (add 727 (c60 s h eq) (add 631 (c36 s h eq) (add 733 (c61 s h eq) (add 541 (c19 s h eq) (add 516 (c15 s h eq) (add 648 (c39 s h eq) (add 651 (c251 s h eq) (add 654 (c42 s h eq) (add 660 (c43 s h eq) (add 534 (c16 s h eq) (add 540 (c18 s h eq) (add 543 (c21 s h eq) (add 675 (c44 s h eq) (add 678 (c47 s h eq) (add 552 (c22 s h eq) (add 681 (c50 s h eq) (add 555 (c249 s h eq) (add 684 (c51 s h eq) (add 558 (c25 s h eq) (add 687 (c54 s h eq) (add 564 (c26 s h eq) (add 441 (c7 s h eq) (add 699 (c55 s h eq) (add 450 (c8 s h eq) (add 708 (c56 s h eq) (add 585 (c27 s h eq) (add 459 (c9 s h eq) (add 462 (c10 s h eq) (add 591 (c28 s h eq) (add 594 (c29 s h eq) (add 723 (c57 s h eq) (add 468 (c11 s h eq) (add 606 (c30 s h eq) (add 612 (c31 s h eq) (add 489 (c248 s h eq) (add 495 (c12 s h eq) (add 498 (c13 s h eq) (add 627 (c32 s h eq) (add 630 (c35 s h eq) (add 633 (c38 s h eq) (add 507 (c14 s h eq) (add 603 (c250 s h eq) (add 532 (c133 s h eq) (add 447 (c135 s h eq) (add 531 (c136 s h eq) (add 537 (c137 s h eq) (add 636 (c138 s h eq) (add 639 (c139 s h eq) (add 721 (c140 s h eq) (add 1667 (c148 s h eq) (add 1664 (c6 s h) (add 697 (c162 s h eq) (add 535 (c1 s h) (add 510 (c157 s h eq) (add 696 (c159 s h eq) (add 702 (c160 s h eq) (add 720 (c161 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c254 : Cut (present s) (2^721) 0 := propagate (add 533 (c253 s h eq) (add 0 (c223 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c255 : Cut (present s) (2^510 ||| 2^535 ||| 2^1651) 0 := propagate (add 1661 (c99 s h eq) (add 1784 (c124 s h eq) (add 1655 (c98 s h eq) (add 1781 (c123 s h eq) (add 1787 (c125 s h eq) (add 1649 (c95 s h eq) (add 1772 (c122 s h eq) (add 1643 (c92 s h eq) (add 1790 (c242 s h eq) (add 1766 (c121 s h eq) (add 1763 (c120 s h eq) (add 1760 (c119 s h eq) (add 1769 (c241 s h eq) (add 1628 (c89 s h eq) (add 1625 (c88 s h eq) (add 1751 (c118 s h eq) (add 1622 (c87 s h eq) (add 1748 (c115 s h eq) (add 1619 (c86 s h eq) (add 1745 (c112 s h eq) (add 1616 (c85 s h eq) (add 1613 (c84 s h eq) (add 1739 (c109 s h eq) (add 1607 (c83 s h eq) (add 1604 (c80 s h eq) (add 1757 (c247 s h eq) (add 1595 (c77 s h eq) (add 1841 (c130 s h eq) (add 1838 (c129 s h eq) (add 1580 (c74 s h eq) (add 1835 (c128 s h eq) (add 1577 (c71 s h eq) (add 1832 (c127 s h eq) (add 1829 (c126 s h eq) (add 1652 (c246 s h eq) (add 1697 (c106 s h eq) (add 1694 (c105 s h eq) (add 1691 (c104 s h eq) (add 1688 (c103 s h eq) (add 1601 (c239 s h eq) (add 1559 (c238 s h eq) (add 1676 (c102 s h eq) (add 1673 (c101 s h eq) (add 1670 (c100 s h eq) (add 1571 (c245 s h eq) (add 1793 (c243 s h eq) (add 1685 (c240 s h eq) (add 1664 (c190 s h eq) (add 1667 (c191 s h eq) (add 0 (c6 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c256 : Cut (present s) (2^535) 0 := propagate (add 677 (c46 s h eq) (add 746 (c62 s h eq) (add 680 (c49 s h eq) (add 650 (c41 s h eq) (add 554 (c24 s h eq) (add 686 (c53 s h eq) (add 533 (c253 s h eq) (add 725 (c59 s h eq) (add 629 (c34 s h eq) (add 698 (c252 s h eq) (add 632 (c37 s h eq) (add 536 (c17 s h eq) (add 542 (c20 s h eq) (add 516 (c15 s h eq) (add 648 (c39 s h eq) (add 651 (c251 s h eq) (add 654 (c42 s h eq) (add 660 (c43 s h eq) (add 534 (c16 s h eq) (add 540 (c18 s h eq) (add 543 (c21 s h eq) (add 675 (c44 s h eq) (add 678 (c47 s h eq) (add 552 (c22 s h eq) (add 681 (c50 s h eq) (add 555 (c249 s h eq) (add 684 (c51 s h eq) (add 558 (c25 s h eq) (add 687 (c54 s h eq) (add 564 (c26 s h eq) (add 441 (c7 s h eq) (add 699 (c55 s h eq) (add 450 (c8 s h eq) (add 708 (c56 s h eq) (add 585 (c27 s h eq) (add 459 (c9 s h eq) (add 462 (c10 s h eq) (add 591 (c28 s h eq) (add 594 (c29 s h eq) (add 723 (c57 s h eq) (add 468 (c11 s h eq) (add 606 (c30 s h eq) (add 612 (c31 s h eq) (add 489 (c248 s h eq) (add 495 (c12 s h eq) (add 498 (c13 s h eq) (add 627 (c32 s h eq) (add 630 (c35 s h eq) (add 633 (c38 s h eq) (add 507 (c14 s h eq) (add 603 (c250 s h eq) (add 1558 (c236 s h eq) (add 1600 (c237 s h eq) (add 1603 (c79 s h eq) (add 1606 (c82 s h eq) (add 1576 (c70 s h eq) (add 1738 (c108 s h eq) (add 1642 (c91 s h eq) (add 1579 (c73 s h eq) (add 1744 (c111 s h eq) (add 1648 (c94 s h eq) (add 1747 (c114 s h eq) (add 1750 (c117 s h eq) (add 1654 (c97 s h eq) (add 1594 (c76 s h eq) (add 537 (c158 s h eq) (add 696 (c159 s h eq) (add 702 (c160 s h eq) (add 720 (c161 s h eq) (add 722 (c215 s h eq) (add 638 (c2 s h) (add 447 (c175 s h eq) (add 531 (c176 s h eq) (add 636 (c179 s h eq) (add 639 (c180 s h eq) (add 510 (c0 s h) (add 1570 (c181 s h eq) (add 1651 (c5 s h) (add 0 (c255 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c257 : Cut (present s) (2^697) 0 := propagate (add 677 (c46 s h eq) (add 746 (c62 s h eq) (add 680 (c49 s h eq) (add 650 (c41 s h eq) (add 554 (c24 s h eq) (add 686 (c53 s h eq) (add 533 (c253 s h eq) (add 725 (c59 s h eq) (add 629 (c34 s h eq) (add 698 (c252 s h eq) (add 632 (c37 s h eq) (add 536 (c17 s h eq) (add 542 (c20 s h eq) (add 722 (c217 s h eq) (add 638 (c228 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c258 : Cut (present s) 0 (2^532) := propagate (add 697 (c257 s h eq) (add 541 (c19 s h eq) (add 733 (c61 s h eq) (add 721 (c254 s h eq) (add 631 (c36 s h eq) (add 727 (c60 s h eq) (add 535 (c256 s h eq) (add 628 (c33 s h eq) (add 724 (c58 s h eq) (add 637 (c227 s h eq) (add 685 (c52 s h eq) (add 553 (c23 s h eq) (add 649 (c40 s h eq) (add 679 (c48 s h eq) (add 676 (c45 s h eq) (add 0 (c1 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c259 : Cut (present s) (2^638) 0 := propagate (add 532 (c258 s h eq) (add 0 (c172 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c260 : Cut (present s) (2^722) 0 := propagate (add 532 (c258 s h eq) (add 0 (c214 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c261 : Cut (present s) 0 0 := propagate (add 638 (c259 s h eq) (add 722 (c260 s h eq) (add 542 (c20 s h eq) (add 536 (c17 s h eq) (add 632 (c37 s h eq) (add 698 (c252 s h eq) (add 629 (c34 s h eq) (add 725 (c59 s h eq) (add 533 (c253 s h eq) (add 686 (c53 s h eq) (add 554 (c24 s h eq) (add 650 (c41 s h eq) (add 680 (c49 s h eq) (add 746 (c62 s h eq) (add 677 (c46 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))) (by decide +kernel)
include s h eq in
theorem close : False := c261 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch22x3
