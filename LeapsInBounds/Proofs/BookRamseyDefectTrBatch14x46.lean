module
public import LeapsInBounds.Proofs.BookRamseyDefectTrColorCut
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch14x46
open LeapsInBounds.Proofs.IncidenceCuts
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {r d : Mat} (s : Layout r 14) (h : Frame r d) (ht : Tinted r)
    (eq : s.block = Model.red 25904685120)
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
include s h in
private theorem c9 : Cut (present s) 0 5242262865576752789566474029899035467083336566318436067815279826619020963731714605855167379198257010082304 := bareCut s h 0 (by decide +kernel)
include s h in
private theorem c10 : Cut (present s) 0 74702526349390900663769035675746816453052799063564388215199935523502592598744641204497027893550050953462784 := bareCut s h 1 (by decide +kernel)
include s h eq in
private theorem c11 : Cut (present s) (2^9) 0 := oneCut s h eq 9 4664 (by decide +kernel)
include s h eq in
private theorem c12 : Cut (present s) (2^10) 0 := oneCut s h eq 10 4664 (by decide +kernel)
include s h eq in
private theorem c13 : Cut (present s) (2^15) 0 := oneCut s h eq 15 4664 (by decide +kernel)
include s h eq in
private theorem c14 : Cut (present s) (2^16) 0 := oneCut s h eq 16 4664 (by decide +kernel)
include s h eq in
private theorem c15 : Cut (present s) (2^18) 0 := oneCut s h eq 18 4305 (by decide +kernel)
include s h eq in
private theorem c16 : Cut (present s) (2^19) 0 := oneCut s h eq 19 4305 (by decide +kernel)
include s h eq in
private theorem c17 : Cut (present s) (2^21) 0 := oneCut s h eq 21 4664 (by decide +kernel)
include s h eq in
private theorem c18 : Cut (present s) (2^22) 0 := oneCut s h eq 22 4664 (by decide +kernel)
include s h eq in
private theorem c19 : Cut (present s) (2^27) 0 := oneCut s h eq 27 4720 (by decide +kernel)
include s h eq in
private theorem c20 : Cut (present s) (2^28) 0 := oneCut s h eq 28 4720 (by decide +kernel)
include s h eq in
private theorem c21 : Cut (present s) (2^30) 0 := oneCut s h eq 30 4305 (by decide +kernel)
include s h eq in
private theorem c22 : Cut (present s) (2^31) 0 := oneCut s h eq 31 4305 (by decide +kernel)
include s h eq in
private theorem c23 : Cut (present s) (2^33) 0 := oneCut s h eq 33 4720 (by decide +kernel)
include s h eq in
private theorem c24 : Cut (present s) (2^34) 0 := oneCut s h eq 34 4720 (by decide +kernel)
include s h eq in
private theorem c25 : Cut (present s) (2^36) 0 := oneCut s h eq 36 4305 (by decide +kernel)
include s h eq in
private theorem c26 : Cut (present s) (2^37) 0 := oneCut s h eq 37 4305 (by decide +kernel)
include s h eq in
private theorem c27 : Cut (present s) (2^39) 0 := oneCut s h eq 39 4720 (by decide +kernel)
include s h eq in
private theorem c28 : Cut (present s) (2^40) 0 := oneCut s h eq 40 4720 (by decide +kernel)
include s h eq in
private theorem c29 : Cut (present s) (2^42) 0 := oneCut s h eq 42 4305 (by decide +kernel)
include s h eq in
private theorem c30 : Cut (present s) (2^43) 0 := oneCut s h eq 43 4305 (by decide +kernel)
include s h eq in
private theorem c31 : Cut (present s) (2^45) 0 := oneCut s h eq 45 4720 (by decide +kernel)
include s h eq in
private theorem c32 : Cut (present s) (2^46) 0 := oneCut s h eq 46 4720 (by decide +kernel)
include s h eq in
private theorem c33 : Cut (present s) (2^84) 0 := oneCut s h eq 84 9788 (by decide +kernel)
include s h eq in
private theorem c34 : Cut (present s) (2^85) 0 := oneCut s h eq 85 9788 (by decide +kernel)
include s h eq in
private theorem c35 : Cut (present s) (2^93) 0 := oneCut s h eq 93 8223 (by decide +kernel)
include s h eq in
private theorem c36 : Cut (present s) (2^94) 0 := oneCut s h eq 94 8223 (by decide +kernel)
include s h eq in
private theorem c37 : Cut (present s) (2^99) 0 := oneCut s h eq 99 4696 (by decide +kernel)
include s h eq in
private theorem c38 : Cut (present s) (2^100) 0 := oneCut s h eq 100 4696 (by decide +kernel)
include s h eq in
private theorem c39 : Cut (present s) (2^102) 0 := oneCut s h eq 102 4305 (by decide +kernel)
include s h eq in
private theorem c40 : Cut (present s) (2^103) 0 := oneCut s h eq 103 4305 (by decide +kernel)
include s h eq in
private theorem c41 : Cut (present s) (2^105) 0 := oneCut s h eq 105 4696 (by decide +kernel)
include s h eq in
private theorem c42 : Cut (present s) (2^106) 0 := oneCut s h eq 106 4696 (by decide +kernel)
include s h eq in
private theorem c43 : Cut (present s) (2^108) 0 := oneCut s h eq 108 8219 (by decide +kernel)
include s h eq in
private theorem c44 : Cut (present s) (2^109) 0 := oneCut s h eq 109 8219 (by decide +kernel)
include s h eq in
private theorem c45 : Cut (present s) (2^111) 0 := oneCut s h eq 111 4696 (by decide +kernel)
include s h eq in
private theorem c46 : Cut (present s) (2^112) 0 := oneCut s h eq 112 4696 (by decide +kernel)
include s h eq in
private theorem c47 : Cut (present s) (2^114) 0 := oneCut s h eq 114 4305 (by decide +kernel)
include s h eq in
private theorem c48 : Cut (present s) (2^115) 0 := oneCut s h eq 115 4305 (by decide +kernel)
include s h eq in
private theorem c49 : Cut (present s) (2^117) 0 := oneCut s h eq 117 4696 (by decide +kernel)
include s h eq in
private theorem c50 : Cut (present s) (2^118) 0 := oneCut s h eq 118 4696 (by decide +kernel)
include s h eq in
private theorem c51 : Cut (present s) (2^120) 0 := oneCut s h eq 120 4305 (by decide +kernel)
include s h eq in
private theorem c52 : Cut (present s) (2^121) 0 := oneCut s h eq 121 4305 (by decide +kernel)
include s h eq in
private theorem c53 : Cut (present s) (2^126) 0 := oneCut s h eq 126 4305 (by decide +kernel)
include s h eq in
private theorem c54 : Cut (present s) (2^127) 0 := oneCut s h eq 127 4305 (by decide +kernel)
include s h eq in
private theorem c55 : Cut (present s) (2^132) 0 := oneCut s h eq 132 4305 (by decide +kernel)
include s h eq in
private theorem c56 : Cut (present s) (2^133) 0 := oneCut s h eq 133 4305 (by decide +kernel)
include s h eq in
private theorem c57 : Cut (present s) (2^135) 0 := oneCut s h eq 135 5164 (by decide +kernel)
include s h eq in
private theorem c58 : Cut (present s) (2^136) 0 := oneCut s h eq 136 5164 (by decide +kernel)
include s h eq in
private theorem c59 : Cut (present s) (2^138) 0 := oneCut s h eq 138 4305 (by decide +kernel)
include s h eq in
private theorem c60 : Cut (present s) (2^139) 0 := oneCut s h eq 139 4305 (by decide +kernel)
include s h eq in
private theorem c61 : Cut (present s) (2^141) 0 := oneCut s h eq 141 5164 (by decide +kernel)
include s h eq in
private theorem c62 : Cut (present s) (2^142) 0 := oneCut s h eq 142 5164 (by decide +kernel)
include s h eq in
private theorem c63 : Cut (present s) (2^144) 0 := oneCut s h eq 144 5168 (by decide +kernel)
include s h eq in
private theorem c64 : Cut (present s) (2^145) 0 := oneCut s h eq 145 5168 (by decide +kernel)
include s h eq in
private theorem c65 : Cut (present s) (2^147) 0 := oneCut s h eq 147 5680 (by decide +kernel)
include s h eq in
private theorem c66 : Cut (present s) (2^148) 0 := oneCut s h eq 148 5680 (by decide +kernel)
include s h eq in
private theorem c67 : Cut (present s) (2^150) 0 := oneCut s h eq 150 5680 (by decide +kernel)
include s h eq in
private theorem c68 : Cut (present s) (2^151) 0 := oneCut s h eq 151 5680 (by decide +kernel)
include s h eq in
private theorem c69 : Cut (present s) (2^156) 0 := oneCut s h eq 156 5156 (by decide +kernel)
include s h eq in
private theorem c70 : Cut (present s) (2^157) 0 := oneCut s h eq 157 5156 (by decide +kernel)
include s h eq in
private theorem c71 : Cut (present s) (2^159) 0 := oneCut s h eq 159 5172 (by decide +kernel)
include s h eq in
private theorem c72 : Cut (present s) (2^160) 0 := oneCut s h eq 160 5172 (by decide +kernel)
include s h eq in
private theorem c73 : Cut (present s) (2^162) 0 := oneCut s h eq 162 5172 (by decide +kernel)
include s h eq in
private theorem c74 : Cut (present s) (2^163) 0 := oneCut s h eq 163 5172 (by decide +kernel)
include s h eq in
private theorem c75 : Cut (present s) (2^165) 0 := oneCut s h eq 165 5172 (by decide +kernel)
include s h eq in
private theorem c76 : Cut (present s) (2^166) 0 := oneCut s h eq 166 5172 (by decide +kernel)
include s h eq in
private theorem c77 : Cut (present s) (2^168) 0 := oneCut s h eq 168 4664 (by decide +kernel)
include s h eq in
private theorem c78 : Cut (present s) (2^169) 0 := oneCut s h eq 169 4664 (by decide +kernel)
include s h eq in
private theorem c79 : Cut (present s) (2^171) 0 := oneCut s h eq 171 4664 (by decide +kernel)
include s h eq in
private theorem c80 : Cut (present s) (2^172) 0 := oneCut s h eq 172 4664 (by decide +kernel)
include s h eq in
private theorem c81 : Cut (present s) (2^174) 0 := oneCut s h eq 174 4664 (by decide +kernel)
include s h eq in
private theorem c82 : Cut (present s) (2^175) 0 := oneCut s h eq 175 4664 (by decide +kernel)
include s h eq in
private theorem c83 : Cut (present s) (2^177) 0 := oneCut s h eq 177 8251 (by decide +kernel)
include s h eq in
private theorem c84 : Cut (present s) (2^178) 0 := oneCut s h eq 178 8251 (by decide +kernel)
include s h eq in
private theorem c85 : Cut (present s) (2^180) 0 := oneCut s h eq 180 4156 (by decide +kernel)
include s h eq in
private theorem c86 : Cut (present s) (2^181) 0 := oneCut s h eq 181 4156 (by decide +kernel)
include s h eq in
private theorem c87 : Cut (present s) (2^183) 0 := oneCut s h eq 183 4156 (by decide +kernel)
include s h eq in
private theorem c88 : Cut (present s) (2^184) 0 := oneCut s h eq 184 4156 (by decide +kernel)
include s h eq in
private theorem c89 : Cut (present s) (2^186) 0 := oneCut s h eq 186 4156 (by decide +kernel)
include s h eq in
private theorem c90 : Cut (present s) (2^187) 0 := oneCut s h eq 187 4156 (by decide +kernel)
include s h eq in
private theorem c91 : Cut (present s) (2^189) 0 := oneCut s h eq 189 8223 (by decide +kernel)
include s h eq in
private theorem c92 : Cut (present s) (2^190) 0 := oneCut s h eq 190 8223 (by decide +kernel)
include s h eq in
private theorem c93 : Cut (present s) (2^195) 0 := oneCut s h eq 195 8254 (by decide +kernel)
include s h eq in
private theorem c94 : Cut (present s) (2^196) 0 := oneCut s h eq 196 8254 (by decide +kernel)
include s h eq in
private theorem c95 : Cut (present s) (2^198) 0 := oneCut s h eq 198 8253 (by decide +kernel)
include s h eq in
private theorem c96 : Cut (present s) (2^199) 0 := oneCut s h eq 199 8253 (by decide +kernel)
include s h eq in
private theorem c97 : Cut (present s) (2^201) 0 := oneCut s h eq 201 4664 (by decide +kernel)
include s h eq in
private theorem c98 : Cut (present s) (2^202) 0 := oneCut s h eq 202 4664 (by decide +kernel)
include s h eq in
private theorem c99 : Cut (present s) (2^204) 0 := oneCut s h eq 204 8219 (by decide +kernel)
include s h eq in
private theorem c100 : Cut (present s) (2^205) 0 := oneCut s h eq 205 8219 (by decide +kernel)
include s h eq in
private theorem c101 : Cut (present s) (2^207) 0 := oneCut s h eq 207 4664 (by decide +kernel)
include s h eq in
private theorem c102 : Cut (present s) (2^208) 0 := oneCut s h eq 208 4664 (by decide +kernel)
include s h eq in
private theorem c103 : Cut (present s) (2^210) 0 := oneCut s h eq 210 4664 (by decide +kernel)
include s h eq in
private theorem c104 : Cut (present s) (2^211) 0 := oneCut s h eq 211 4664 (by decide +kernel)
include s h eq in
private theorem c105 : Cut (present s) (2^213) 0 := oneCut s h eq 213 4664 (by decide +kernel)
include s h eq in
private theorem c106 : Cut (present s) (2^214) 0 := oneCut s h eq 214 4664 (by decide +kernel)
include s h eq in
private theorem c107 : Cut (present s) (2^216) 0 := oneCut s h eq 216 9227 (by decide +kernel)
include s h eq in
private theorem c108 : Cut (present s) (2^217) 0 := oneCut s h eq 217 9227 (by decide +kernel)
include s h eq in
private theorem c109 : Cut (present s) (2^219) 0 := oneCut s h eq 219 5129 (by decide +kernel)
include s h eq in
private theorem c110 : Cut (present s) (2^220) 0 := oneCut s h eq 220 5129 (by decide +kernel)
include s h eq in
private theorem c111 : Cut (present s) (2^222) 0 := oneCut s h eq 222 5130 (by decide +kernel)
include s h eq in
private theorem c112 : Cut (present s) (2^223) 0 := oneCut s h eq 223 5130 (by decide +kernel)
include s h eq in
private theorem c113 : Cut (present s) (2^225) 0 := oneCut s h eq 225 4171 (by decide +kernel)
include s h eq in
private theorem c114 : Cut (present s) (2^226) 0 := oneCut s h eq 226 4171 (by decide +kernel)
include s h eq in
private theorem c115 : Cut (present s) (2^228) 0 := oneCut s h eq 228 5132 (by decide +kernel)
include s h eq in
private theorem c116 : Cut (present s) (2^229) 0 := oneCut s h eq 229 5132 (by decide +kernel)
include s h eq in
private theorem c117 : Cut (present s) (2^231) 0 := oneCut s h eq 231 5129 (by decide +kernel)
include s h eq in
private theorem c118 : Cut (present s) (2^232) 0 := oneCut s h eq 232 5129 (by decide +kernel)
include s h eq in
private theorem c119 : Cut (present s) (2^234) 0 := oneCut s h eq 234 5130 (by decide +kernel)
include s h eq in
private theorem c120 : Cut (present s) (2^235) 0 := oneCut s h eq 235 5130 (by decide +kernel)
include s h eq in
private theorem c121 : Cut (present s) (2^237) 0 := oneCut s h eq 237 4171 (by decide +kernel)
include s h eq in
private theorem c122 : Cut (present s) (2^238) 0 := oneCut s h eq 238 4171 (by decide +kernel)
include s h eq in
private theorem c123 : Cut (present s) (2^240) 0 := oneCut s h eq 240 80 (by decide +kernel)
include s h eq in
private theorem c124 : Cut (present s) (2^241) 0 := oneCut s h eq 241 80 (by decide +kernel)
include s h eq in
private theorem c125 : Cut (present s) (2^243) 0 := oneCut s h eq 243 80 (by decide +kernel)
include s h eq in
private theorem c126 : Cut (present s) (2^244) 0 := oneCut s h eq 244 80 (by decide +kernel)
include s h eq in
private theorem c127 : Cut (present s) (2^246) 0 := oneCut s h eq 246 80 (by decide +kernel)
include s h eq in
private theorem c128 : Cut (present s) (2^247) 0 := oneCut s h eq 247 80 (by decide +kernel)
include s h eq in
private theorem c129 : Cut (present s) (2^249) 0 := oneCut s h eq 249 80 (by decide +kernel)
include s h eq in
private theorem c130 : Cut (present s) (2^250) 0 := oneCut s h eq 250 80 (by decide +kernel)
include s h eq in
private theorem c131 : Cut (present s) (2^252) 0 := oneCut s h eq 252 80 (by decide +kernel)
include s h eq in
private theorem c132 : Cut (present s) (2^253) 0 := oneCut s h eq 253 80 (by decide +kernel)
include s h eq in
private theorem c133 : Cut (present s) (2^255) 0 := oneCut s h eq 255 80 (by decide +kernel)
include s h eq in
private theorem c134 : Cut (present s) (2^258) 0 := oneCut s h eq 258 80 (by decide +kernel)
include s h eq in
private theorem c135 : Cut (present s) (2^259) 0 := oneCut s h eq 259 80 (by decide +kernel)
include s h eq in
private theorem c136 : Cut (present s) (2^261) 0 := oneCut s h eq 261 80 (by decide +kernel)
include s h eq in
private theorem c137 : Cut (present s) (2^264) 0 := oneCut s h eq 264 80 (by decide +kernel)
include s h eq in
private theorem c138 : Cut (present s) (2^265) 0 := oneCut s h eq 265 80 (by decide +kernel)
include s h eq in
private theorem c139 : Cut (present s) (2^267) 0 := oneCut s h eq 267 80 (by decide +kernel)
include s h eq in
private theorem c140 : Cut (present s) (2^268) 0 := oneCut s h eq 268 80 (by decide +kernel)
include s h eq in
private theorem c141 : Cut (present s) (2^270) 0 := oneCut s h eq 270 80 (by decide +kernel)
include s h eq in
private theorem c142 : Cut (present s) (2^271) 0 := oneCut s h eq 271 80 (by decide +kernel)
include s h eq in
private theorem c143 : Cut (present s) (2^273) 0 := oneCut s h eq 273 4171 (by decide +kernel)
include s h eq in
private theorem c144 : Cut (present s) (2^274) 0 := oneCut s h eq 274 4171 (by decide +kernel)
include s h eq in
private theorem c145 : Cut (present s) (2^276) 0 := oneCut s h eq 276 80 (by decide +kernel)
include s h eq in
private theorem c146 : Cut (present s) (2^277) 0 := oneCut s h eq 277 80 (by decide +kernel)
include s h eq in
private theorem c147 : Cut (present s) (2^279) 0 := oneCut s h eq 279 80 (by decide +kernel)
include s h eq in
private theorem c148 : Cut (present s) (2^282) 0 := oneCut s h eq 282 80 (by decide +kernel)
include s h eq in
private theorem c149 : Cut (present s) (2^283) 0 := oneCut s h eq 283 80 (by decide +kernel)
include s h eq in
private theorem c150 : Cut (present s) (2^285) 0 := oneCut s h eq 285 8223 (by decide +kernel)
include s h eq in
private theorem c151 : Cut (present s) (2^288) 0 := oneCut s h eq 288 8219 (by decide +kernel)
include s h eq in
private theorem c152 : Cut (present s) (2^289) 0 := oneCut s h eq 289 8219 (by decide +kernel)
include s h eq in
private theorem c153 : Cut (present s) (2^294) 0 := oneCut s h eq 294 5378 (by decide +kernel)
include s h eq in
private theorem c154 : Cut (present s) (2^297) 0 := oneCut s h eq 297 5123 (by decide +kernel)
include s h eq in
private theorem c155 : Cut (present s) (2^298) 0 := oneCut s h eq 298 5123 (by decide +kernel)
include s h eq in
private theorem c156 : Cut (present s) (2^300) 0 := oneCut s h eq 300 8219 (by decide +kernel)
include s h eq in
private theorem c157 : Cut (present s) (2^301) 0 := oneCut s h eq 301 8219 (by decide +kernel)
include s h eq in
private theorem c158 : Cut (present s) (2^310) 0 := oneCut s h eq 310 5187 (by decide +kernel)
include s h eq in
private theorem c159 : Cut (present s) (2^312) 0 := oneCut s h eq 312 4728 (by decide +kernel)
include s h eq in
private theorem c160 : Cut (present s) (2^313) 0 := oneCut s h eq 313 4728 (by decide +kernel)
include s h eq in
private theorem c161 : Cut (present s) (2^315) 0 := oneCut s h eq 315 4728 (by decide +kernel)
include s h eq in
private theorem c162 : Cut (present s) (2^316) 0 := oneCut s h eq 316 4728 (by decide +kernel)
include s h eq in
private theorem c163 : Cut (present s) (2^318) 0 := oneCut s h eq 318 4728 (by decide +kernel)
include s h eq in
private theorem c164 : Cut (present s) (2^319) 0 := oneCut s h eq 319 4728 (by decide +kernel)
include s h eq in
private theorem c165 : Cut (present s) (2^321) 0 := oneCut s h eq 321 4171 (by decide +kernel)
include s h eq in
private theorem c166 : Cut (present s) (2^322) 0 := oneCut s h eq 322 4171 (by decide +kernel)
include s h eq in
private theorem c167 : Cut (present s) (2^324) 0 := oneCut s h eq 324 4204 (by decide +kernel)
include s h eq in
private theorem c168 : Cut (present s) (2^325) 0 := oneCut s h eq 325 4204 (by decide +kernel)
include s h eq in
private theorem c169 : Cut (present s) (2^327) 0 := oneCut s h eq 327 4204 (by decide +kernel)
include s h eq in
private theorem c170 : Cut (present s) (2^328) 0 := oneCut s h eq 328 4204 (by decide +kernel)
include s h eq in
private theorem c171 : Cut (present s) (2^331) 0 := oneCut s h eq 331 4204 (by decide +kernel)
include s h eq in
private theorem c172 : Cut (present s) (2^334) 0 := oneCut s h eq 334 4171 (by decide +kernel)
include s h eq in
private theorem c173 : Cut (present s) (2^336) 0 := oneCut s h eq 336 80 (by decide +kernel)
include s h eq in
private theorem c174 : Cut (present s) (2^337) 0 := oneCut s h eq 337 80 (by decide +kernel)
include s h eq in
private theorem c175 : Cut (present s) (2^339) 0 := oneCut s h eq 339 80 (by decide +kernel)
include s h eq in
private theorem c176 : Cut (present s) (2^340) 0 := oneCut s h eq 340 80 (by decide +kernel)
include s h eq in
private theorem c177 : Cut (present s) (2^342) 0 := oneCut s h eq 342 80 (by decide +kernel)
include s h eq in
private theorem c178 : Cut (present s) (2^343) 0 := oneCut s h eq 343 80 (by decide +kernel)
include s h eq in
private theorem c179 : Cut (present s) (2^345) 0 := oneCut s h eq 345 80 (by decide +kernel)
include s h eq in
private theorem c180 : Cut (present s) (2^346) 0 := oneCut s h eq 346 80 (by decide +kernel)
include s h eq in
private theorem c181 : Cut (present s) (2^348) 0 := oneCut s h eq 348 80 (by decide +kernel)
include s h eq in
private theorem c182 : Cut (present s) (2^349) 0 := oneCut s h eq 349 80 (by decide +kernel)
include s h eq in
private theorem c183 : Cut (present s) (2^351) 0 := oneCut s h eq 351 80 (by decide +kernel)
include s h eq in
private theorem c184 : Cut (present s) (2^355) 0 := oneCut s h eq 355 80 (by decide +kernel)
include s h eq in
private theorem c185 : Cut (present s) (2^405) 0 := oneCut s h eq 405 4664 (by decide +kernel)
include s h eq in
private theorem c186 : Cut (present s) (2^417) 0 := oneCut s h eq 417 4720 (by decide +kernel)
include s h eq in
private theorem c187 : Cut (present s) (2^418) 0 := oneCut s h eq 418 4720 (by decide +kernel)
include s h eq in
private theorem c188 : Cut (present s) (2^419) 0 := oneCut s h eq 419 4720 (by decide +kernel)
include s h eq in
private theorem c189 : Cut (present s) (2^423) 0 := oneCut s h eq 423 4720 (by decide +kernel)
include s h eq in
private theorem c190 : Cut (present s) (2^426) 0 := oneCut s h eq 426 4720 (by decide +kernel)
include s h eq in
private theorem c191 : Cut (present s) (2^427) 0 := oneCut s h eq 427 4720 (by decide +kernel)
include s h eq in
private theorem c192 : Cut (present s) (2^428) 0 := oneCut s h eq 428 4720 (by decide +kernel)
include s h eq in
private theorem c193 : Cut (present s) (2^429) 0 := oneCut s h eq 429 4720 (by decide +kernel)
include s h eq in
private theorem c194 : Cut (present s) (2^441) 0 := oneCut s h eq 441 4305 (by decide +kernel)
include s h eq in
private theorem c195 : Cut (present s) (2^459) 0 := oneCut s h eq 459 4249 (by decide +kernel)
include s h eq in
private theorem c196 : Cut (present s) (2^463) 0 := oneCut s h eq 463 5840 (by decide +kernel)
include s h eq in
private theorem c197 : Cut (present s) (2^465) 0 := oneCut s h eq 465 4249 (by decide +kernel)
include s h eq in
private theorem c198 : Cut (present s) (2^468) 0 := oneCut s h eq 468 5148 (by decide +kernel)
include s h eq in
private theorem c199 : Cut (present s) (2^489) 0 := oneCut s h eq 489 4696 (by decide +kernel)
include s h eq in
private theorem c200 : Cut (present s) (2^490) 0 := oneCut s h eq 490 4696 (by decide +kernel)
include s h eq in
private theorem c201 : Cut (present s) (2^491) 0 := oneCut s h eq 491 4696 (by decide +kernel)
include s h eq in
private theorem c202 : Cut (present s) (2^495) 0 := oneCut s h eq 495 4696 (by decide +kernel)
include s h eq in
private theorem c203 : Cut (present s) (2^498) 0 := oneCut s h eq 498 4696 (by decide +kernel)
include s h eq in
private theorem c204 : Cut (present s) (2^499) 0 := oneCut s h eq 499 4696 (by decide +kernel)
include s h eq in
private theorem c205 : Cut (present s) (2^500) 0 := oneCut s h eq 500 4696 (by decide +kernel)
include s h eq in
private theorem c206 : Cut (present s) (2^501) 0 := oneCut s h eq 501 4696 (by decide +kernel)
include s h eq in
private theorem c207 : Cut (present s) (2^516) 0 := oneCut s h eq 516 1028 (by decide +kernel)
include s h eq in
private theorem c208 : Cut (present s) (2^517) 0 := oneCut s h eq 517 1028 (by decide +kernel)
include s h eq in
private theorem c209 : Cut (present s) (2^518) 0 := oneCut s h eq 518 1028 (by decide +kernel)
include s h eq in
private theorem c210 : Cut (present s) (2^519) 0 := oneCut s h eq 519 1028 (by decide +kernel)
include s h eq in
private theorem c211 : Cut (present s) (2^522) 0 := oneCut s h eq 522 1028 (by decide +kernel)
include s h eq in
private theorem c212 : Cut (present s) (2^523) 0 := oneCut s h eq 523 1028 (by decide +kernel)
include s h eq in
private theorem c213 : Cut (present s) (2^524) 0 := oneCut s h eq 524 1028 (by decide +kernel)
include s h eq in
private theorem c214 : Cut (present s) (2^525) 0 := oneCut s h eq 525 1028 (by decide +kernel)
include s h eq in
private theorem c215 : Cut (present s) (2^531) 0 := oneCut s h eq 531 4305 (by decide +kernel)
include s h eq in
private theorem c216 : Cut (present s) (2^534) 0 := oneCut s h eq 534 5680 (by decide +kernel)
include s h eq in
private theorem c217 : Cut (present s) (2^535) 0 := oneCut s h eq 535 5296 (by decide +kernel)
include s h eq in
private theorem c218 : Cut (present s) (2^536) 0 := oneCut s h eq 536 5296 (by decide +kernel)
include s h eq in
private theorem c219 : Cut (present s) (2^537) 0 := oneCut s h eq 537 4305 (by decide +kernel)
include s h eq in
private theorem c220 : Cut (present s) (2^540) 0 := oneCut s h eq 540 5156 (by decide +kernel)
include s h eq in
private theorem c221 : Cut (present s) (2^546) 0 := oneCut s h eq 546 5172 (by decide +kernel)
include s h eq in
private theorem c222 : Cut (present s) (2^552) 0 := oneCut s h eq 552 4664 (by decide +kernel)
include s h eq in
private theorem c223 : Cut (present s) (2^553) 0 := oneCut s h eq 553 4664 (by decide +kernel)
include s h eq in
private theorem c224 : Cut (present s) (2^554) 0 := oneCut s h eq 554 4664 (by decide +kernel)
include s h eq in
private theorem c225 : Cut (present s) (2^555) 0 := oneCut s h eq 555 4249 (by decide +kernel)
include s h eq in
private theorem c226 : Cut (present s) (2^558) 0 := oneCut s h eq 558 4664 (by decide +kernel)
include s h eq in
private theorem c227 : Cut (present s) (2^559) 0 := oneCut s h eq 559 4664 (by decide +kernel)
include s h eq in
private theorem c228 : Cut (present s) (2^560) 0 := oneCut s h eq 560 4664 (by decide +kernel)
include s h eq in
private theorem c229 : Cut (present s) (2^561) 0 := oneCut s h eq 561 8251 (by decide +kernel)
include s h eq in
private theorem c230 : Cut (present s) (2^564) 0 := oneCut s h eq 564 4156 (by decide +kernel)
include s h eq in
private theorem c231 : Cut (present s) (2^570) 0 := oneCut s h eq 570 4156 (by decide +kernel)
include s h eq in
private theorem c232 : Cut (present s) (2^585) 0 := oneCut s h eq 585 192 (by decide +kernel)
include s h eq in
private theorem c233 : Cut (present s) (2^594) 0 := oneCut s h eq 594 192 (by decide +kernel)
include s h eq in
private theorem c234 : Cut (present s) (2^603) 0 := oneCut s h eq 603 192 (by decide +kernel)
include s h eq in
private theorem c235 : Cut (present s) (2^606) 0 := oneCut s h eq 606 192 (by decide +kernel)
include s h eq in
private theorem c236 : Cut (present s) (2^607) 0 := oneCut s h eq 607 192 (by decide +kernel)
include s h eq in
private theorem c237 : Cut (present s) (2^608) 0 := oneCut s h eq 608 192 (by decide +kernel)
include s h eq in
private theorem c238 : Cut (present s) (2^609) 0 := oneCut s h eq 609 4171 (by decide +kernel)
include s h eq in
private theorem c239 : Cut (present s) (2^612) 0 := oneCut s h eq 612 192 (by decide +kernel)
include s h eq in
private theorem c240 : Cut (present s) (2^618) 0 := oneCut s h eq 618 192 (by decide +kernel)
include s h eq in
private theorem c241 : Cut (present s) (2^630) 0 := oneCut s h eq 630 80 (by decide +kernel)
include s h eq in
private theorem c242 : Cut (present s) (2^648) 0 := oneCut s h eq 648 80 (by decide +kernel)
include s h eq in
private theorem c243 : Cut (present s) (2^654) 0 := oneCut s h eq 654 80 (by decide +kernel)
include s h eq in
private theorem c244 : Cut (present s) (2^675) 0 := oneCut s h eq 675 192 (by decide +kernel)
include s h eq in
private theorem c245 : Cut (present s) (2^678) 0 := oneCut s h eq 678 192 (by decide +kernel)
include s h eq in
private theorem c246 : Cut (present s) (2^679) 0 := oneCut s h eq 679 192 (by decide +kernel)
include s h eq in
private theorem c247 : Cut (present s) (2^680) 0 := oneCut s h eq 680 192 (by decide +kernel)
include s h eq in
private theorem c248 : Cut (present s) (2^681) 0 := oneCut s h eq 681 192 (by decide +kernel)
include s h eq in
private theorem c249 : Cut (present s) (2^684) 0 := oneCut s h eq 684 8219 (by decide +kernel)
include s h eq in
private theorem c250 : Cut (present s) (2^696) 0 := oneCut s h eq 696 192 (by decide +kernel)
include s h eq in
private theorem c251 : Cut (present s) (2^697) 0 := oneCut s h eq 697 192 (by decide +kernel)
include s h eq in
private theorem c252 : Cut (present s) (2^698) 0 := oneCut s h eq 698 192 (by decide +kernel)
include s h eq in
private theorem c253 : Cut (present s) (2^699) 0 := oneCut s h eq 699 192 (by decide +kernel)
include s h eq in
private theorem c254 : Cut (present s) (2^702) 0 := oneCut s h eq 702 192 (by decide +kernel)
include s h eq in
private theorem c255 : Cut (present s) (2^703) 0 := oneCut s h eq 703 192 (by decide +kernel)
include s h eq in
private theorem c256 : Cut (present s) (2^704) 0 := oneCut s h eq 704 192 (by decide +kernel)
include s h eq in
private theorem c257 : Cut (present s) (2^705) 0 := oneCut s h eq 705 4171 (by decide +kernel)
include s h eq in
private theorem c258 : Cut (present s) (2^708) 0 := oneCut s h eq 708 4204 (by decide +kernel)
include s h eq in
private theorem c259 : Cut (present s) (2^720) 0 := oneCut s h eq 720 80 (by decide +kernel)
include s h eq in
private theorem c260 : Cut (present s) (2^726) 0 := oneCut s h eq 726 80 (by decide +kernel)
include s h eq in
private theorem c261 : Cut (present s) (2^790) 0 := oneCut s h eq 790 4664 (by decide +kernel)
include s h eq in
private theorem c262 : Cut (present s) (2^801) 0 := oneCut s h eq 801 4720 (by decide +kernel)
include s h eq in
private theorem c263 : Cut (present s) (2^802) 0 := oneCut s h eq 802 4720 (by decide +kernel)
include s h eq in
private theorem c264 : Cut (present s) (2^803) 0 := oneCut s h eq 803 4720 (by decide +kernel)
include s h eq in
private theorem c265 : Cut (present s) (2^807) 0 := oneCut s h eq 807 4720 (by decide +kernel)
include s h eq in
private theorem c266 : Cut (present s) (2^808) 0 := oneCut s h eq 808 4720 (by decide +kernel)
include s h eq in
private theorem c267 : Cut (present s) (2^809) 0 := oneCut s h eq 809 4720 (by decide +kernel)
include s h eq in
private theorem c268 : Cut (present s) (2^811) 0 := oneCut s h eq 811 4305 (by decide +kernel)
include s h eq in
private theorem c269 : Cut (present s) (2^814) 0 := oneCut s h eq 814 4720 (by decide +kernel)
include s h eq in
private theorem c270 : Cut (present s) (2^835) 0 := oneCut s h eq 835 5382 (by decide +kernel)
include s h eq in
private theorem c271 : Cut (present s) (2^849) 0 := oneCut s h eq 849 1088 (by decide +kernel)
include s h eq in
private theorem c272 : Cut (present s) (2^850) 0 := oneCut s h eq 850 1088 (by decide +kernel)
include s h eq in
private theorem c273 : Cut (present s) (2^851) 0 := oneCut s h eq 851 1088 (by decide +kernel)
include s h eq in
private theorem c274 : Cut (present s) (2^852) 0 := oneCut s h eq 852 5164 (by decide +kernel)
include s h eq in
private theorem c275 : Cut (present s) (2^853) 0 := oneCut s h eq 853 5164 (by decide +kernel)
include s h eq in
private theorem c276 : Cut (present s) (2^854) 0 := oneCut s h eq 854 5164 (by decide +kernel)
include s h eq in
private theorem c277 : Cut (present s) (2^859) 0 := oneCut s h eq 859 5382 (by decide +kernel)
include s h eq in
private theorem c278 : Cut (present s) (2^862) 0 := oneCut s h eq 862 8223 (by decide +kernel)
include s h eq in
private theorem c279 : Cut (present s) (2^874) 0 := oneCut s h eq 874 4696 (by decide +kernel)
include s h eq in
private theorem c280 : Cut (present s) (2^880) 0 := oneCut s h eq 880 4696 (by decide +kernel)
include s h eq in
private theorem c281 : Cut (present s) (2^895) 0 := oneCut s h eq 895 4305 (by decide +kernel)
include s h eq in
private theorem c282 : Cut (present s) (2^901) 0 := oneCut s h eq 901 4305 (by decide +kernel)
include s h eq in
private theorem c283 : Cut (present s) (2^904) 0 := oneCut s h eq 904 4396 (by decide +kernel)
include s h eq in
private theorem c284 : Cut (present s) (2^915) 0 := oneCut s h eq 915 5424 (by decide +kernel)
include s h eq in
private theorem c285 : Cut (present s) (2^916) 0 := oneCut s h eq 916 5680 (by decide +kernel)
include s h eq in
private theorem c286 : Cut (present s) (2^917) 0 := oneCut s h eq 917 5424 (by decide +kernel)
include s h eq in
private theorem c287 : Cut (present s) (2^919) 0 := oneCut s h eq 919 5170 (by decide +kernel)
include s h eq in
private theorem c288 : Cut (present s) (2^922) 0 := oneCut s h eq 922 5410 (by decide +kernel)
include s h eq in
private theorem c289 : Cut (present s) (2^925) 0 := oneCut s h eq 925 4404 (by decide +kernel)
include s h eq in
private theorem c290 : Cut (present s) (2^928) 0 := oneCut s h eq 928 4404 (by decide +kernel)
include s h eq in
private theorem c291 : Cut (present s) (2^936) 0 := oneCut s h eq 936 4664 (by decide +kernel)
include s h eq in
private theorem c292 : Cut (present s) (2^937) 0 := oneCut s h eq 937 4664 (by decide +kernel)
include s h eq in
private theorem c293 : Cut (present s) (2^938) 0 := oneCut s h eq 938 4664 (by decide +kernel)
include s h eq in
private theorem c294 : Cut (present s) (2^939) 0 := oneCut s h eq 939 4664 (by decide +kernel)
include s h eq in
private theorem c295 : Cut (present s) (2^940) 0 := oneCut s h eq 940 4664 (by decide +kernel)
include s h eq in
private theorem c296 : Cut (present s) (2^941) 0 := oneCut s h eq 941 4664 (by decide +kernel)
include s h eq in
private theorem c297 : Cut (present s) (2^943) 0 := oneCut s h eq 943 4664 (by decide +kernel)
include s h eq in
private theorem c298 : Cut (present s) (2^946) 0 := oneCut s h eq 946 8251 (by decide +kernel)
include s h eq in
private theorem c299 : Cut (present s) (2^949) 0 := oneCut s h eq 949 4156 (by decide +kernel)
include s h eq in
private theorem c300 : Cut (present s) (2^952) 0 := oneCut s h eq 952 4156 (by decide +kernel)
include s h eq in
private theorem c301 : Cut (present s) (2^970) 0 := oneCut s h eq 970 4664 (by decide +kernel)
include s h eq in
private theorem c302 : Cut (present s) (2^976) 0 := oneCut s h eq 976 4664 (by decide +kernel)
include s h eq in
private theorem c303 : Cut (present s) (2^987) 0 := oneCut s h eq 987 1088 (by decide +kernel)
include s h eq in
private theorem c304 : Cut (present s) (2^988) 0 := oneCut s h eq 988 1088 (by decide +kernel)
include s h eq in
private theorem c305 : Cut (present s) (2^989) 0 := oneCut s h eq 989 1088 (by decide +kernel)
include s h eq in
private theorem c306 : Cut (present s) (2^991) 0 := oneCut s h eq 991 5130 (by decide +kernel)
include s h eq in
private theorem c307 : Cut (present s) (2^994) 0 := oneCut s h eq 994 4171 (by decide +kernel)
include s h eq in
private theorem c308 : Cut (present s) (2^997) 0 := oneCut s h eq 997 5132 (by decide +kernel)
include s h eq in
private theorem c309 : Cut (present s) (2^1000) 0 := oneCut s h eq 1000 5133 (by decide +kernel)
include s h eq in
private theorem c310 : Cut (present s) (2^1011) 0 := oneCut s h eq 1011 80 (by decide +kernel)
include s h eq in
private theorem c311 : Cut (present s) (2^1012) 0 := oneCut s h eq 1012 80 (by decide +kernel)
include s h eq in
private theorem c312 : Cut (present s) (2^1013) 0 := oneCut s h eq 1013 80 (by decide +kernel)
include s h eq in
private theorem c313 : Cut (present s) (2^1015) 0 := oneCut s h eq 1015 80 (by decide +kernel)
include s h eq in
private theorem c314 : Cut (present s) (2^1018) 0 := oneCut s h eq 1018 80 (by decide +kernel)
include s h eq in
private theorem c315 : Cut (present s) (2^1021) 0 := oneCut s h eq 1021 80 (by decide +kernel)
include s h eq in
private theorem c316 : Cut (present s) (2^1032) 0 := oneCut s h eq 1032 80 (by decide +kernel)
include s h eq in
private theorem c317 : Cut (present s) (2^1033) 0 := oneCut s h eq 1033 80 (by decide +kernel)
include s h eq in
private theorem c318 : Cut (present s) (2^1034) 0 := oneCut s h eq 1034 80 (by decide +kernel)
include s h eq in
private theorem c319 : Cut (present s) (2^1035) 0 := oneCut s h eq 1035 80 (by decide +kernel)
include s h eq in
private theorem c320 : Cut (present s) (2^1036) 0 := oneCut s h eq 1036 80 (by decide +kernel)
include s h eq in
private theorem c321 : Cut (present s) (2^1037) 0 := oneCut s h eq 1037 80 (by decide +kernel)
include s h eq in
private theorem c322 : Cut (present s) (2^1039) 0 := oneCut s h eq 1039 80 (by decide +kernel)
include s h eq in
private theorem c323 : Cut (present s) (2^1042) 0 := oneCut s h eq 1042 4171 (by decide +kernel)
include s h eq in
private theorem c324 : Cut (present s) (2^1045) 0 := oneCut s h eq 1045 80 (by decide +kernel)
include s h eq in
private theorem c325 : Cut (present s) (2^1081) 0 := oneCut s h eq 1081 4728 (by decide +kernel)
include s h eq in
private theorem c326 : Cut (present s) (2^1084) 0 := oneCut s h eq 1084 4728 (by decide +kernel)
include s h eq in
private theorem c327 : Cut (present s) (2^1105) 0 := oneCut s h eq 1105 80 (by decide +kernel)
include s h eq in
private theorem c328 : Cut (present s) (2^1108) 0 := oneCut s h eq 1108 80 (by decide +kernel)
include s h eq in
private theorem c329 : Cut (present s) (2^1233) 0 := oneCut s h eq 1233 4249 (by decide +kernel)
include s h eq in
private theorem c330 : Cut (present s) (2^1282) 0 := oneCut s h eq 1282 1088 (by decide +kernel)
include s h eq in
private theorem c331 : Cut (present s) (2^1323) 0 := oneCut s h eq 1323 4249 (by decide +kernel)
include s h eq in
private theorem c332 : Cut (present s) (2^1327) 0 := oneCut s h eq 1327 4664 (by decide +kernel)
include s h eq in
private theorem c333 : Cut (present s) (2^1575) 0 := oneCut s h eq 1575 5644 (by decide +kernel)
include s h eq in
private theorem c334 : Cut (present s) (2^1576) 0 := oneCut s h eq 1576 5644 (by decide +kernel)
include s h eq in
private theorem c335 : Cut (present s) (2^1578) 0 := oneCut s h eq 1578 4305 (by decide +kernel)
include s h eq in
private theorem c336 : Cut (present s) (2^1579) 0 := oneCut s h eq 1579 4305 (by decide +kernel)
include s h eq in
private theorem c337 : Cut (present s) (2^1580) 0 := oneCut s h eq 1580 4305 (by decide +kernel)
include s h eq in
private theorem c338 : Cut (present s) (2^1593) 0 := oneCut s h eq 1593 528 (by decide +kernel)
include s h eq in
private theorem c339 : Cut (present s) (2^1594) 0 := oneCut s h eq 1594 528 (by decide +kernel)
include s h eq in
private theorem c340 : Cut (present s) (2^1595) 0 := oneCut s h eq 1595 528 (by decide +kernel)
include s h eq in
private theorem c341 : Cut (present s) (2^1599) 0 := oneCut s h eq 1599 528 (by decide +kernel)
include s h eq in
private theorem c342 : Cut (present s) (2^1600) 0 := oneCut s h eq 1600 528 (by decide +kernel)
include s h eq in
private theorem c343 : Cut (present s) (2^1601) 0 := oneCut s h eq 1601 528 (by decide +kernel)
include s h eq in
private theorem c344 : Cut (present s) (2^1602) 0 := oneCut s h eq 1602 528 (by decide +kernel)
include s h eq in
private theorem c345 : Cut (present s) (2^1603) 0 := oneCut s h eq 1603 528 (by decide +kernel)
include s h eq in
private theorem c346 : Cut (present s) (2^1604) 0 := oneCut s h eq 1604 528 (by decide +kernel)
include s h eq in
private theorem c347 : Cut (present s) (2^1605) 0 := oneCut s h eq 1605 528 (by decide +kernel)
include s h eq in
private theorem c348 : Cut (present s) (2^1606) 0 := oneCut s h eq 1606 528 (by decide +kernel)
include s h eq in
private theorem c349 : Cut (present s) (2^1607) 0 := oneCut s h eq 1607 528 (by decide +kernel)
include s h eq in
private theorem c350 : Cut (present s) (2^1613) 0 := oneCut s h eq 1613 528 (by decide +kernel)
include s h eq in
private theorem c351 : Cut (present s) (2^1616) 0 := oneCut s h eq 1616 528 (by decide +kernel)
include s h eq in
private theorem c352 : Cut (present s) (2^1619) 0 := oneCut s h eq 1619 528 (by decide +kernel)
include s h eq in
private theorem c353 : Cut (present s) (2^1622) 0 := oneCut s h eq 1622 528 (by decide +kernel)
include s h eq in
private theorem c354 : Cut (present s) (2^1625) 0 := oneCut s h eq 1625 528 (by decide +kernel)
include s h eq in
private theorem c355 : Cut (present s) (2^1628) 0 := oneCut s h eq 1628 528 (by decide +kernel)
include s h eq in
private theorem c356 : Cut (present s) (2^1631) 0 := oneCut s h eq 1631 8223 (by decide +kernel)
include s h eq in
private theorem c357 : Cut (present s) (2^1647) 0 := oneCut s h eq 1647 5668 (by decide +kernel)
include s h eq in
private theorem c358 : Cut (present s) (2^1648) 0 := oneCut s h eq 1648 5668 (by decide +kernel)
include s h eq in
private theorem c359 : Cut (present s) (2^1650) 0 := oneCut s h eq 1650 4305 (by decide +kernel)
include s h eq in
private theorem c360 : Cut (present s) (2^1651) 0 := oneCut s h eq 1651 4305 (by decide +kernel)
include s h eq in
private theorem c361 : Cut (present s) (2^1652) 0 := oneCut s h eq 1652 4305 (by decide +kernel)
include s h eq in
private theorem c362 : Cut (present s) (2^1661) 0 := oneCut s h eq 1661 4664 (by decide +kernel)
include s h eq in
private theorem c363 : Cut (present s) (2^1664) 0 := oneCut s h eq 1664 4305 (by decide +kernel)
include s h eq in
private theorem c364 : Cut (present s) (2^1667) 0 := oneCut s h eq 1667 4664 (by decide +kernel)
include s h eq in
private theorem c365 : Cut (present s) (2^1670) 0 := oneCut s h eq 1670 4305 (by decide +kernel)
include s h eq in
private theorem c366 : Cut (present s) (2^1673) 0 := oneCut s h eq 1673 4652 (by decide +kernel)
include s h eq in
private theorem c367 : Cut (present s) (2^1676) 0 := oneCut s h eq 1676 4305 (by decide +kernel)
include s h eq in
private theorem c368 : Cut (present s) (2^1679) 0 := oneCut s h eq 1679 4652 (by decide +kernel)
include s h eq in
private theorem c369 : Cut (present s) (2^1685) 0 := oneCut s h eq 1685 528 (by decide +kernel)
include s h eq in
private theorem c370 : Cut (present s) (2^1688) 0 := oneCut s h eq 1688 528 (by decide +kernel)
include s h eq in
private theorem c371 : Cut (present s) (2^1691) 0 := oneCut s h eq 1691 528 (by decide +kernel)
include s h eq in
private theorem c372 : Cut (present s) (2^1694) 0 := oneCut s h eq 1694 528 (by decide +kernel)
include s h eq in
private theorem c373 : Cut (present s) (2^1697) 0 := oneCut s h eq 1697 528 (by decide +kernel)
include s h eq in
private theorem c374 : Cut (present s) (2^1700) 0 := oneCut s h eq 1700 528 (by decide +kernel)
include s h eq in
private theorem c375 : Cut (present s) (2^1703) 0 := oneCut s h eq 1703 528 (by decide +kernel)
include s h eq in
private theorem c376 : Cut (present s) (2^1737) 0 := oneCut s h eq 1737 576 (by decide +kernel)
include s h eq in
private theorem c377 : Cut (present s) (2^1738) 0 := oneCut s h eq 1738 576 (by decide +kernel)
include s h eq in
private theorem c378 : Cut (present s) (2^1739) 0 := oneCut s h eq 1739 576 (by decide +kernel)
include s h eq in
private theorem c379 : Cut (present s) (2^1743) 0 := oneCut s h eq 1743 576 (by decide +kernel)
include s h eq in
private theorem c380 : Cut (present s) (2^1744) 0 := oneCut s h eq 1744 576 (by decide +kernel)
include s h eq in
private theorem c381 : Cut (present s) (2^1745) 0 := oneCut s h eq 1745 576 (by decide +kernel)
include s h eq in
private theorem c382 : Cut (present s) (2^1746) 0 := oneCut s h eq 1746 576 (by decide +kernel)
include s h eq in
private theorem c383 : Cut (present s) (2^1747) 0 := oneCut s h eq 1747 576 (by decide +kernel)
include s h eq in
private theorem c384 : Cut (present s) (2^1748) 0 := oneCut s h eq 1748 576 (by decide +kernel)
include s h eq in
private theorem c385 : Cut (present s) (2^1749) 0 := oneCut s h eq 1749 576 (by decide +kernel)
include s h eq in
private theorem c386 : Cut (present s) (2^1750) 0 := oneCut s h eq 1750 576 (by decide +kernel)
include s h eq in
private theorem c387 : Cut (present s) (2^1751) 0 := oneCut s h eq 1751 576 (by decide +kernel)
include s h eq in
private theorem c388 : Cut (present s) (2^1757) 0 := oneCut s h eq 1757 576 (by decide +kernel)
include s h eq in
private theorem c389 : Cut (present s) (2^1760) 0 := oneCut s h eq 1760 576 (by decide +kernel)
include s h eq in
private theorem c390 : Cut (present s) (2^1763) 0 := oneCut s h eq 1763 4171 (by decide +kernel)
include s h eq in
private theorem c391 : Cut (present s) (2^1766) 0 := oneCut s h eq 1766 576 (by decide +kernel)
include s h eq in
private theorem c392 : Cut (present s) (2^1769) 0 := oneCut s h eq 1769 576 (by decide +kernel)
include s h eq in
private theorem c393 : Cut (present s) (2^1772) 0 := oneCut s h eq 1772 576 (by decide +kernel)
include s h eq in
private theorem c394 : Cut (present s) (2^1775) 0 := oneCut s h eq 1775 4171 (by decide +kernel)
include s h eq in
private theorem c395 : Cut (present s) (2^1781) 0 := oneCut s h eq 1781 80 (by decide +kernel)
include s h eq in
private theorem c396 : Cut (present s) (2^1784) 0 := oneCut s h eq 1784 80 (by decide +kernel)
include s h eq in
private theorem c397 : Cut (present s) (2^1787) 0 := oneCut s h eq 1787 80 (by decide +kernel)
include s h eq in
private theorem c398 : Cut (present s) (2^1790) 0 := oneCut s h eq 1790 80 (by decide +kernel)
include s h eq in
private theorem c399 : Cut (present s) (2^1796) 0 := oneCut s h eq 1796 80 (by decide +kernel)
include s h eq in
private theorem c400 : Cut (present s) (2^1829) 0 := oneCut s h eq 1829 576 (by decide +kernel)
include s h eq in
private theorem c401 : Cut (present s) (2^1832) 0 := oneCut s h eq 1832 576 (by decide +kernel)
include s h eq in
private theorem c402 : Cut (present s) (2^1835) 0 := oneCut s h eq 1835 576 (by decide +kernel)
include s h eq in
private theorem c403 : Cut (present s) (2^1838) 0 := oneCut s h eq 1838 8219 (by decide +kernel)
include s h eq in
private theorem c404 : Cut (present s) (2^1841) 0 := oneCut s h eq 1841 576 (by decide +kernel)
include s h eq in
private theorem c405 : Cut (present s) (2^1965) 0 := oneCut s h eq 1965 1088 (by decide +kernel)
include s h eq in
private theorem c406 : Cut (present s) (2^2037) 0 := oneCut s h eq 2037 5684 (by decide +kernel)
include s h eq in
private theorem c407 : Cut (present s) (2^2051) 0 := oneCut s h eq 2051 4664 (by decide +kernel)
include s h eq in
private theorem c408 : Cut (present s) (2^2060) 0 := oneCut s h eq 2060 4652 (by decide +kernel)
include s h eq in
private theorem c409 : Cut (present s) (2^2350) 0 := oneCut s h eq 2350 1088 (by decide +kernel)
include s h eq in
private theorem c410 : Cut (present s) (2^2374) 0 := oneCut s h eq 2374 528 (by decide +kernel)
include s h eq in
private theorem c411 : Cut (present s) (2^2387) 0 := oneCut s h eq 2387 528 (by decide +kernel)
include s h eq in
private theorem c412 : Cut (present s) (2^2393) 0 := oneCut s h eq 2393 528 (by decide +kernel)
include s h eq in
private theorem c413 : Cut (present s) (2^508 ||| 2^509) 0 := pairCut s h eq 509 508 8454273 (by decide +kernel)
include s h eq in
private theorem c414 : Cut (present s) (2^462 ||| 2^508) 0 := pairCut s h eq 462 508 142612048 (by decide +kernel)
include s h eq in
private theorem c415 : Cut (present s) (2^508 ||| 2^825) 0 := pairCut s h eq 825 508 412161282 (by decide +kernel)
include s h eq in
private theorem c416 : Cut (present s) (2^508 ||| 2^827) 0 := pairCut s h eq 827 508 412161282 (by decide +kernel)
include s h eq in
private theorem c417 : Cut (present s) (2^464 ||| 2^1581) 0 := pairCut s h eq 1581 464 67639504 (by decide +kernel)
include s h eq in
private theorem c418 : Cut (present s) (2^450 ||| 2^464) 0 := pairCut s h eq 450 464 9437328 (by decide +kernel)
include s h eq in
private theorem c419 : Cut (present s) (2^464 ||| 2^474) 0 := pairCut s h eq 474 464 9437328 (by decide +kernel)
include s h eq in
private theorem c420 : Cut (present s) (2^507 ||| 2^508) 0 := pairCut s h eq 507 508 8454273 (by decide +kernel)
include s h eq in
private theorem c421 : Cut (present s) (2^464 ||| 2^508 ||| 2^510) 0 := manyCut s h eq {464,508,510} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c422 : Cut (present s) (2^508 ||| 2^513) 0 := pairCut s h eq 513 508 8454273 (by decide +kernel)
include s h eq in
private theorem c423 : Cut (present s) (2^462 ||| 2^512) 0 := pairCut s h eq 462 512 201332304 (by decide +kernel)
include s h eq in
private theorem c424 : Cut (present s) (2^474 ||| 2^508 ||| 2^512) 0 := manyCut s h eq {474,508,512} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c425 : Cut (present s) (2^510 ||| 2^512) 0 := pairCut s h eq 510 512 273748049 (by decide +kernel)
include s h eq in
private theorem c426 : Cut (present s) (2^450 ||| 2^1581) 0 := pairCut s h eq 1581 450 201332296 (by decide +kernel)
include s h eq in
private theorem c427 : Cut (present s) (2^508 ||| 2^838) 0 := pairCut s h eq 838 508 75502854 (by decide +kernel)
include s h eq in
private theorem c428 : Cut (present s) (2^1557 ||| 2^1558) 0 := pairCut s h eq 1558 1557 272109624 (by decide +kernel)
include s h eq in
private theorem c429 : Cut (present s) (2^1557 ||| 2^1559) 0 := pairCut s h eq 1559 1557 272109624 (by decide +kernel)
include s h eq in
private theorem c430 : Cut (present s) (2^855 ||| 2^1570) 0 := pairCut s h eq 855 1570 441980196 (by decide +kernel)
include s h eq in
private theorem c431 : Cut (present s) (2^1570 ||| 2^1571) 0 := pairCut s h eq 1571 1570 269160459 (by decide +kernel)
include s h eq in
private theorem c432 : Cut (present s) (2^1570 ||| 2^1577) 0 := pairCut s h eq 1577 1570 34079240 (by decide +kernel)
include s h eq in
private theorem c433 : Cut (present s) (2^1570 ||| 2^1583) 0 := pairCut s h eq 1583 1570 269160459 (by decide +kernel)
include s h eq in
private theorem c434 : Cut (present s) (2^508 ||| 2^512 ||| 2^1570 ||| 2^1643) 0 := manyCut s h eq {508,512,1570,1643} {2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c435 : Cut (present s) (2^1570 ||| 2^1649) 0 := pairCut s h eq 1649 1570 167777316 (by decide +kernel)
include s h eq in
private theorem c436 : Cut (present s) (2^1570 ||| 2^1655) 0 := pairCut s h eq 1655 1570 167777572 (by decide +kernel)
include s h eq in
private theorem c437 : Cut (present s) (2^855 ||| 2^1582) 0 := pairCut s h eq 855 1582 270340125 (by decide +kernel)
include s h eq in
private theorem c438 : Cut (present s) (2^508 ||| 2^512 ||| 2^891) 0 := manyCut s h eq {508,512,891} {3,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c439 : Cut (present s) (2^1582 ||| 2^1583) 0 := pairCut s h eq 1583 1582 269160459 (by decide +kernel)
include s h eq in
private theorem c440 : Cut (present s) (2^1557 ||| 2^1582 ||| 2^1655) 0 := manyCut s h eq {1557,1582,1655} {0,1,2} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c441 : Cut (present s) (2^826 ||| 2^1582) 0 := pairCut s h eq 826 1582 335747596 (by decide +kernel)
include s h eq in
private theorem c442 : Cut (present s) (2^832 ||| 2^1582) 0 := pairCut s h eq 832 1582 201333320 (by decide +kernel)
include s h eq in
private theorem c443 : Cut (present s) (2^856 ||| 2^1582) 0 := pairCut s h eq 856 1582 270340125 (by decide +kernel)
include s h eq in
private theorem c444 : Cut (present s) (2^508 ||| 2^892) 0 := pairCut s h eq 892 508 411638788 (by decide +kernel)
include s h eq in
private theorem c445 : Cut (present s) (2^898 ||| 2^1582) 0 := pairCut s h eq 898 1582 269160459 (by decide +kernel)
include s h eq in
private theorem c446 : Cut (present s) (2^1060 ||| 2^1582) 0 := pairCut s h eq 1060 1582 335747596 (by decide +kernel)
include s h eq in
private theorem c447 : Cut (present s) (2^843 ||| 2^844) 0 := pairCut s h eq 843 844 270077977 (by decide +kernel)
include s h eq in
private theorem c448 : Cut (present s) (2^844 ||| 2^845) 0 := pairCut s h eq 845 844 270077977 (by decide +kernel)
include s h eq in
private theorem c449 : Cut (present s) (2^831 ||| 2^833) 0 := pairCut s h eq 833 831 17039620 (by decide +kernel)
include s h eq in
private theorem c450 : Cut (present s) (2^831 ||| 2^844 ||| 2^848) 0 := manyCut s h eq {831,844,848} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c451 : Cut (present s) (2^831 ||| 2^857) 0 := pairCut s h eq 857 831 270340125 (by decide +kernel)
include s h eq in
private theorem c452 : Cut (present s) (2^508 ||| 2^512 ||| 2^893) 0 := manyCut s h eq {508,512,893} {3,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c453 : Cut (present s) (2^833 ||| 2^844 ||| 2^846) 0 := manyCut s h eq {833,844,846} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c454 : Cut (present s) (2^846 ||| 2^848) 0 := pairCut s h eq 848 846 16908546 (by decide +kernel)
include s h eq in
private theorem c455 : Cut (present s) (2^844 ||| 2^857) 0 := pairCut s h eq 857 844 270077977 (by decide +kernel)
include s h eq in
private theorem c456 : Cut (present s) (2^846 ||| 2^847) 0 := pairCut s h eq 846 847 16908546 (by decide +kernel)
include s h eq in
private theorem c457 : Cut (present s) (2^831 ||| 2^845 ||| 2^847) 0 := manyCut s h eq {831,845,847} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c458 : Cut (present s) (2^847 ||| 2^848) 0 := pairCut s h eq 848 847 16908546 (by decide +kernel)
include s h eq in
private theorem c459 : Cut (present s) (2^833 ||| 2^843 ||| 2^847) 0 := manyCut s h eq {833,843,847} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c460 : Cut (present s) (2^843 ||| 2^845) 0 := pairCut s h eq 845 843 270077977 (by decide +kernel)
include s h eq in
private theorem c461 : Cut (present s) (2^843 ||| 2^857) 0 := pairCut s h eq 857 843 270077977 (by decide +kernel)
include s h eq in
private theorem c462 : Cut (present s) (2^508 ||| 2^512 ||| 2^1571 ||| 2^1642) 0 := manyCut s h eq {508,512,1571,1642} {2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c463 : Cut (present s) (2^1577 ||| 2^1642) 0 := pairCut s h eq 1577 1642 167777292 (by decide +kernel)
include s h eq in
private theorem c464 : Cut (present s) (2^1642 ||| 2^1643) 0 := pairCut s h eq 1643 1642 35652128 (by decide +kernel)
include s h eq in
private theorem c465 : Cut (present s) (2^1642 ||| 2^1649) 0 := pairCut s h eq 1649 1642 35652128 (by decide +kernel)
include s h eq in
private theorem c466 : Cut (present s) (2^1642 ||| 2^1655) 0 := pairCut s h eq 1655 1642 35652128 (by decide +kernel)
include s h eq in
private theorem c467 : Cut (present s) (2^855 ||| 2^1583) 0 := pairCut s h eq 855 1583 270340125 (by decide +kernel)
include s h eq in
private theorem c468 : Cut (present s) (2^450 ||| 2^826 ||| 2^831) 0 := manyCut s h eq {450,826,831} {3,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c469 : Cut (present s) (2^831 ||| 2^832) 0 := pairCut s h eq 832 831 17039620 (by decide +kernel)
include s h eq in
private theorem c470 : Cut (present s) (2^845 ||| 2^856) 0 := pairCut s h eq 856 845 270077977 (by decide +kernel)
include s h eq in
private theorem c471 : Cut (present s) (2^898 ||| 2^1583) 0 := pairCut s h eq 898 1583 269160459 (by decide +kernel)
include s h eq in
private theorem c472 : Cut (present s) (2^508 ||| 2^1060) 0 := pairCut s h eq 1060 508 348200065 (by decide +kernel)
include s h eq in
private theorem c473 : Cut (present s) (2^826 ||| 2^848) 0 := pairCut s h eq 826 848 16908546 (by decide +kernel)
include s h eq in
private theorem c474 : Cut (present s) (2^831 ||| 2^856) 0 := pairCut s h eq 856 831 270340125 (by decide +kernel)
include s h eq in
private theorem c475 : Cut (present s) (2^848 ||| 2^1060) 0 := pairCut s h eq 1060 848 83891393 (by decide +kernel)
include s h eq in
private theorem c476 : Cut (present s) (2^450 ||| 2^826 ||| 2^833) 0 := manyCut s h eq {450,826,833} {3,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c477 : Cut (present s) (2^832 ||| 2^833) 0 := pairCut s h eq 832 833 17039620 (by decide +kernel)
include s h eq in
private theorem c478 : Cut (present s) (2^833 ||| 2^856) 0 := pairCut s h eq 856 833 270340125 (by decide +kernel)
include s h eq in
private theorem c479 : Cut (present s) (2^832 ||| 2^843 ||| 2^848) 0 := manyCut s h eq {832,843,848} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c480 : Cut (present s) (2^843 ||| 2^856) 0 := pairCut s h eq 856 843 270077977 (by decide +kernel)
include s h eq in
private theorem c481 : Cut (present s) (2^857 ||| 2^1583) 0 := pairCut s h eq 857 1583 270340125 (by decide +kernel)
include s h eq in
private theorem c482 : Cut (present s) (2^826 ||| 2^846) 0 := pairCut s h eq 826 846 16908546 (by decide +kernel)
include s h eq in
private theorem c483 : Cut (present s) (2^846 ||| 2^1060) 0 := pairCut s h eq 1060 846 83891393 (by decide +kernel)
include s h eq in
private theorem c484 : Cut (present s) (2^832 ||| 2^845 ||| 2^846) 0 := manyCut s h eq {832,845,846} {4} {1} 0 (by decide +kernel)
include s h eq in
private theorem c485 : Cut (present s) (2^1557 ||| 2^1577 ||| 2^1654) 0 := manyCut s h eq {1557,1577,1654} {2} {2} 0 (by decide +kernel)
include s h eq in
private theorem c486 : Cut (present s) (2^1557 ||| 2^1583 ||| 2^1654) 0 := manyCut s h eq {1557,1583,1654} {0,1,2} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c487 : Cut (present s) (2^1643 ||| 2^1654) 0 := pairCut s h eq 1643 1654 35652128 (by decide +kernel)
include s h eq in
private theorem c488 : Cut (present s) (2^1649 ||| 2^1654) 0 := pairCut s h eq 1649 1654 2359332 (by decide +kernel)
include s h eq in
private theorem c489 : Cut (present s) (2^1654 ||| 2^1655) 0 := pairCut s h eq 1655 1654 2359332 (by decide +kernel)
include s h eq in
private theorem c490 : Cut (present s) (2^855 ||| 2^1571) 0 := pairCut s h eq 855 1571 470357284 (by decide +kernel)
include s h eq in
private theorem c491 : Cut (present s) (2^898 ||| 2^1571) 0 := pairCut s h eq 898 1571 269160459 (by decide +kernel)
include s h eq in
private theorem c492 : Cut (present s) (2^832 ||| 2^857) 0 := pairCut s h eq 857 832 270340125 (by decide +kernel)
include s h eq in
private theorem c493 : Cut (present s) (2^856 ||| 2^857) 0 := pairCut s h eq 857 856 270077977 (by decide +kernel)
include s h eq in
private theorem c494 : Cut (present s) (2^1569 ||| 2^1570) 0 := pairCut s h eq 1570 1569 269160459 (by decide +kernel)
include s h eq in
private theorem c495 : Cut (present s) (2^508 ||| 2^512 ||| 2^1569 ||| 2^1642) 0 := manyCut s h eq {508,512,1569,1642} {2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c496 : Cut (present s) (2^1569 ||| 2^1571) 0 := pairCut s h eq 1571 1569 269160459 (by decide +kernel)
include s h eq in
private theorem c497 : Cut (present s) (2^1569 ||| 2^1577) 0 := pairCut s h eq 1577 1569 34079240 (by decide +kernel)
include s h eq in
private theorem c498 : Cut (present s) (2^1569 ||| 2^1583) 0 := pairCut s h eq 1583 1569 269160459 (by decide +kernel)
include s h eq in
private theorem c499 : Cut (present s) (2^1569 ||| 2^1649) 0 := pairCut s h eq 1649 1569 167777316 (by decide +kernel)
include s h eq in
private theorem c500 : Cut (present s) (2^1569 ||| 2^1655) 0 := pairCut s h eq 1655 1569 167777572 (by decide +kernel)
include s h eq in
private theorem c501 : Cut (present s) (2^1558 ||| 2^1559) 0 := pairCut s h eq 1558 1559 272109624 (by decide +kernel)
include s h eq in
private theorem c502 : Cut (present s) (2^855 ||| 2^1569) 0 := pairCut s h eq 855 1569 441980196 (by decide +kernel)
include s h eq in
private theorem c503 : Cut (present s) (2^898 ||| 2^1569) 0 := pairCut s h eq 898 1569 269160459 (by decide +kernel)
include s h eq in
private theorem c504 : Cut (present s) (2^508 ||| 2^512 ||| 2^1570 ||| 2^1641) 0 := manyCut s h eq {508,512,1570,1641} {2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c505 : Cut (present s) (2^1641 ||| 2^1642) 0 := pairCut s h eq 1642 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c506 : Cut (present s) (2^1641 ||| 2^1654) 0 := pairCut s h eq 1654 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c507 : Cut (present s) (2^508 ||| 2^512 ||| 2^1571 ||| 2^1641) 0 := manyCut s h eq {508,512,1571,1641} {2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c508 : Cut (present s) (2^1577 ||| 2^1641) 0 := pairCut s h eq 1577 1641 167777292 (by decide +kernel)
include s h eq in
private theorem c509 : Cut (present s) (2^1641 ||| 2^1643) 0 := pairCut s h eq 1643 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c510 : Cut (present s) (2^1641 ||| 2^1649) 0 := pairCut s h eq 1649 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c511 : Cut (present s) (2^1641 ||| 2^1655) 0 := pairCut s h eq 1655 1641 35652128 (by decide +kernel)
include s h eq in
private theorem c512 : Cut (present s) (2^825 ||| 2^1653) 0 := pairCut s h eq 825 1653 335747620 (by decide +kernel)
include s h eq in
private theorem c513 : Cut (present s) (2^831 ||| 2^1653) 0 := pairCut s h eq 831 1653 354688292 (by decide +kernel)
include s h eq in
private theorem c514 : Cut (present s) (2^843 ||| 2^1653) 0 := pairCut s h eq 843 1653 151001636 (by decide +kernel)
include s h eq in
private theorem c515 : Cut (present s) (2^846 ||| 2^1653) 0 := pairCut s h eq 846 1653 151001636 (by decide +kernel)
include s h eq in
private theorem c516 : Cut (present s) (2^855 ||| 2^1653) 0 := pairCut s h eq 855 1653 67378468 (by decide +kernel)
include s h eq in
private theorem c517 : Cut (present s) (2^891 ||| 2^1653) 0 := pairCut s h eq 891 1653 354688292 (by decide +kernel)
include s h eq in
private theorem c518 : Cut (present s) (2^511 ||| 2^512) 0 := pairCut s h eq 512 511 273748049 (by decide +kernel)
include s h eq in
private theorem c519 : Cut (present s) (2^462 ||| 2^511) 0 := pairCut s h eq 462 511 201332304 (by decide +kernel)
include s h eq in
private theorem c520 : Cut (present s) (2^464 ||| 2^507 ||| 2^511) 0 := manyCut s h eq {464,507,511} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c521 : Cut (present s) (2^510 ||| 2^511) 0 := pairCut s h eq 510 511 273748049 (by decide +kernel)
include s h eq in
private theorem c522 : Cut (present s) (2^464 ||| 2^511 ||| 2^513) 0 := manyCut s h eq {464,511,513} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c523 : Cut (present s) (2^474 ||| 2^509 ||| 2^511) 0 := manyCut s h eq {474,509,511} {3} {0} 0 (by decide +kernel)
include s h eq in
private theorem c524 : Cut (present s) (2^507 ||| 2^509) 0 := pairCut s h eq 507 509 8454273 (by decide +kernel)
include s h eq in
private theorem c525 : Cut (present s) (2^509 ||| 2^513) 0 := pairCut s h eq 513 509 8454273 (by decide +kernel)
include s h eq in
private theorem c526 : Cut (present s) (2^509 ||| 2^825) 0 := pairCut s h eq 825 509 412161282 (by decide +kernel)
include s h eq in
private theorem c527 : Cut (present s) (2^509 ||| 2^827) 0 := pairCut s h eq 827 509 412161282 (by decide +kernel)
include s h eq in
private theorem c528 : Cut (present s) (2^509 ||| 2^838) 0 := pairCut s h eq 838 509 75502854 (by decide +kernel)
include s h eq in
private theorem c529 : Cut (present s) (2^509 ||| 2^511 ||| 2^1570 ||| 2^1643) 0 := manyCut s h eq {509,511,1570,1643} {2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c530 : Cut (present s) (2^509 ||| 2^511 ||| 2^891) 0 := manyCut s h eq {509,511,891} {3,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c531 : Cut (present s) (2^509 ||| 2^511 ||| 2^892) 0 := manyCut s h eq {509,511,892} {3,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c532 : Cut (present s) (2^509 ||| 2^893) 0 := pairCut s h eq 893 509 411638788 (by decide +kernel)
include s h eq in
private theorem c533 : Cut (present s) (2^509 ||| 2^511 ||| 2^1571 ||| 2^1642) 0 := manyCut s h eq {509,511,1571,1642} {2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c534 : Cut (present s) (2^51 ||| 2^831) 0 := pairCut s h eq 51 831 336664868 (by decide +kernel)
include s h eq in
private theorem c535 : Cut (present s) (2^54 ||| 2^450 ||| 2^831) 0 := manyCut s h eq {54,450,831} {3,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c536 : Cut (present s) (2^57 ||| 2^831) 0 := pairCut s h eq 57 831 201333028 (by decide +kernel)
include s h eq in
private theorem c537 : Cut (present s) (2^60 ||| 2^831) 0 := pairCut s h eq 60 831 201335850 (by decide +kernel)
include s h eq in
private theorem c538 : Cut (present s) (2^63 ||| 2^831) 0 := pairCut s h eq 63 831 336927776 (by decide +kernel)
include s h eq in
private theorem c539 : Cut (present s) (2^66 ||| 2^450 ||| 2^831) 0 := manyCut s h eq {66,450,831} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c540 : Cut (present s) (2^69 ||| 2^450 ||| 2^831) 0 := manyCut s h eq {69,450,831} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c541 : Cut (present s) (2^72 ||| 2^1557 ||| 2^1583) 0 := manyCut s h eq {72,1557,1583} {0,1,2} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c542 : Cut (present s) (2^75 ||| 2^845) 0 := pairCut s h eq 75 845 270077977 (by decide +kernel)
include s h eq in
private theorem c543 : Cut (present s) (2^81 ||| 2^845) 0 := pairCut s h eq 81 845 270077977 (by decide +kernel)
include s h eq in
private theorem c544 : Cut (present s) (2^87 ||| 2^845) 0 := pairCut s h eq 87 845 270077977 (by decide +kernel)
include s h eq in
private theorem c545 : Cut (present s) (2^90 ||| 2^450 ||| 2^831) 0 := manyCut s h eq {90,450,831} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c546 : Cut (present s) (2^123 ||| 2^509 ||| 2^511) 0 := manyCut s h eq {123,509,511} {3,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c547 : Cut (present s) (2^129 ||| 2^1583) 0 := pairCut s h eq 129 1583 269160459 (by decide +kernel)
include s h eq in
private theorem c548 : Cut (present s) (2^153 ||| 2^831 ||| 2^845) 0 := manyCut s h eq {153,831,845} {0,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c549 : Cut (present s) (2^291 ||| 2^1060) 0 := pairCut s h eq 291 1060 538845214 (by decide +kernel)
include s h eq in
private theorem c550 : Cut (present s) (2^303 ||| 2^1060) 0 := pairCut s h eq 303 1060 4259905 (by decide +kernel)
include s h eq in
private theorem c551 : Cut (present s) (2^52 ||| 2^831) 0 := pairCut s h eq 52 831 336664868 (by decide +kernel)
include s h eq in
private theorem c552 : Cut (present s) (2^55 ||| 2^78 ||| 2^450 ||| 2^511 ||| 2^831 ||| 2^845 ||| 2^1557) 0 := manyCut s h eq {55,78,450,511,831,845,1557} {0,3,5,6} {2} 3 (by decide +kernel)
include s h eq in
private theorem c553 : Cut (present s) (2^58 ||| 2^831) 0 := pairCut s h eq 58 831 470882596 (by decide +kernel)
include s h eq in
private theorem c554 : Cut (present s) (2^61 ||| 2^831) 0 := pairCut s h eq 61 831 471082026 (by decide +kernel)
include s h eq in
private theorem c555 : Cut (present s) (2^64 ||| 2^450 ||| 2^831) 0 := manyCut s h eq {64,450,831} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c556 : Cut (present s) (2^67 ||| 2^450 ||| 2^831) 0 := manyCut s h eq {67,450,831} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c557 : Cut (present s) (2^70 ||| 2^450 ||| 2^831) 0 := manyCut s h eq {70,450,831} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c558 : Cut (present s) (2^73 ||| 2^78 ||| 2^845) 0 := manyCut s h eq {73,78,845} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c559 : Cut (present s) (2^76 ||| 2^845) 0 := pairCut s h eq 76 845 270077977 (by decide +kernel)
include s h eq in
private theorem c560 : Cut (present s) (2^78 ||| 2^79 ||| 2^845) 0 := manyCut s h eq {78,79,845} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c561 : Cut (present s) (2^78 ||| 2^82) 0 := pairCut s h eq 82 78 270209051 (by decide +kernel)
include s h eq in
private theorem c562 : Cut (present s) (2^88 ||| 2^845) 0 := pairCut s h eq 88 845 270077977 (by decide +kernel)
include s h eq in
private theorem c563 : Cut (present s) (2^78 ||| 2^91 ||| 2^845) 0 := manyCut s h eq {78,91,845} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c564 : Cut (present s) (2^124 ||| 2^509 ||| 2^511) 0 := manyCut s h eq {124,509,511} {3,5} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c565 : Cut (present s) (2^130 ||| 2^1583) 0 := pairCut s h eq 130 1583 269160459 (by decide +kernel)
include s h eq in
private theorem c566 : Cut (present s) (2^154 ||| 2^1642) 0 := pairCut s h eq 154 1642 372252208 (by decide +kernel)
include s h eq in
private theorem c567 : Cut (present s) (2^78 ||| 2^292) 0 := pairCut s h eq 292 78 605754497 (by decide +kernel)
include s h eq in
private theorem c568 : Cut (present s) (2^295 ||| 2^1060) 0 := pairCut s h eq 295 1060 6291552 (by decide +kernel)
include s h eq in
private theorem c569 : Cut (present s) (2^304 ||| 2^1060) 0 := pairCut s h eq 304 1060 4259905 (by decide +kernel)
include s h eq in
private theorem c570 : Cut (present s) (2^307 ||| 2^1060) 0 := pairCut s h eq 307 1060 6291552 (by decide +kernel)
include s h eq in
private theorem c571 : Cut (present s) (2^51 ||| 2^833) 0 := pairCut s h eq 51 833 336664868 (by decide +kernel)
include s h eq in
private theorem c572 : Cut (present s) (2^54 ||| 2^450 ||| 2^833) 0 := manyCut s h eq {54,450,833} {3,5} {2} 1 (by decide +kernel)
include s h eq in
private theorem c573 : Cut (present s) (2^57 ||| 2^833) 0 := pairCut s h eq 57 833 470882596 (by decide +kernel)
include s h eq in
private theorem c574 : Cut (present s) (2^60 ||| 2^833) 0 := pairCut s h eq 60 833 471082026 (by decide +kernel)
include s h eq in
private theorem c575 : Cut (present s) (2^63 ||| 2^450 ||| 2^833) 0 := manyCut s h eq {63,450,833} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c576 : Cut (present s) (2^66 ||| 2^450 ||| 2^833) 0 := manyCut s h eq {66,450,833} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c577 : Cut (present s) (2^69 ||| 2^450 ||| 2^833) 0 := manyCut s h eq {69,450,833} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c578 : Cut (present s) (2^75 ||| 2^833) 0 := pairCut s h eq 75 833 470882596 (by decide +kernel)
include s h eq in
private theorem c579 : Cut (present s) (2^81 ||| 2^843) 0 := pairCut s h eq 81 843 270077977 (by decide +kernel)
include s h eq in
private theorem c580 : Cut (present s) (2^87 ||| 2^833) 0 := pairCut s h eq 87 833 270340125 (by decide +kernel)
include s h eq in
private theorem c581 : Cut (present s) (2^90 ||| 2^450 ||| 2^833) 0 := manyCut s h eq {90,450,833} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c582 : Cut (present s) (2^153 ||| 2^833 ||| 2^843) 0 := manyCut s h eq {153,833,843} {0,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c583 : Cut (present s) (2^52 ||| 2^833) 0 := pairCut s h eq 52 833 336664868 (by decide +kernel)
include s h eq in
private theorem c584 : Cut (present s) (2^55 ||| 2^78 ||| 2^450 ||| 2^511 ||| 2^833 ||| 2^843 ||| 2^1557) 0 := manyCut s h eq {55,78,450,511,833,843,1557} {0,3,5,6} {2} 3 (by decide +kernel)
include s h eq in
private theorem c585 : Cut (present s) (2^58 ||| 2^833) 0 := pairCut s h eq 58 833 470882596 (by decide +kernel)
include s h eq in
private theorem c586 : Cut (present s) (2^61 ||| 2^833) 0 := pairCut s h eq 61 833 471082026 (by decide +kernel)
include s h eq in
private theorem c587 : Cut (present s) (2^64 ||| 2^833) 0 := pairCut s h eq 64 833 336927872 (by decide +kernel)
include s h eq in
private theorem c588 : Cut (present s) (2^67 ||| 2^450 ||| 2^833) 0 := manyCut s h eq {67,450,833} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c589 : Cut (present s) (2^70 ||| 2^450 ||| 2^833) 0 := manyCut s h eq {70,450,833} {2,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c590 : Cut (present s) (2^73 ||| 2^78 ||| 2^843) 0 := manyCut s h eq {73,78,843} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c591 : Cut (present s) (2^76 ||| 2^833) 0 := pairCut s h eq 76 833 470882596 (by decide +kernel)
include s h eq in
private theorem c592 : Cut (present s) (2^78 ||| 2^79 ||| 2^843) 0 := manyCut s h eq {78,79,843} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c593 : Cut (present s) (2^88 ||| 2^833) 0 := pairCut s h eq 88 833 270340125 (by decide +kernel)
include s h eq in
private theorem c594 : Cut (present s) (2^78 ||| 2^91 ||| 2^843) 0 := manyCut s h eq {78,91,843} {3,4} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c595 : Cut (present s) (2^72 ||| 2^1557 ||| 2^1654) 0 := manyCut s h eq {72,1557,1654} {0,1,2} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c596 : Cut (present s) (2^129 ||| 2^1571) 0 := pairCut s h eq 129 1571 269160459 (by decide +kernel)
include s h eq in
private theorem c597 : Cut (present s) (2^130 ||| 2^1571) 0 := pairCut s h eq 130 1571 269160459 (by decide +kernel)
include s h eq in
private theorem c598 : Cut (present s) (2^154 ||| 2^1654) 0 := pairCut s h eq 154 1654 372252208 (by decide +kernel)
include s h eq in
private theorem c599 : Cut (present s) (2^857 ||| 2^1571) 0 := pairCut s h eq 857 1571 201332004 (by decide +kernel)
include s h eq in
private theorem c600 : Cut (present s) (2^509 ||| 2^511 ||| 2^1569 ||| 2^1642) 0 := manyCut s h eq {509,511,1569,1642} {2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c601 : Cut (present s) (2^509 ||| 2^511 ||| 2^1569 ||| 2^1643) 0 := manyCut s h eq {509,511,1569,1643} {2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c602 : Cut (present s) (2^54 ||| 2^1569) 0 := pairCut s h eq 54 1569 469899848 (by decide +kernel)
include s h eq in
private theorem c603 : Cut (present s) (2^69 ||| 2^1569) 0 := pairCut s h eq 69 1569 201333320 (by decide +kernel)
include s h eq in
private theorem c604 : Cut (present s) (2^72 ||| 2^1559 ||| 2^1654) 0 := manyCut s h eq {72,1559,1654} {0,1,2} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c605 : Cut (present s) (2^129 ||| 2^1569) 0 := pairCut s h eq 129 1569 269160459 (by decide +kernel)
include s h eq in
private theorem c606 : Cut (present s) (2^153 ||| 2^1569) 0 := pairCut s h eq 153 1569 201333320 (by decide +kernel)
include s h eq in
private theorem c607 : Cut (present s) (2^55 ||| 2^78 ||| 2^450 ||| 2^831 ||| 2^845 ||| 2^1060 ||| 2^1559) 0 := manyCut s h eq {55,78,450,831,845,1060,1559} {3,5} {2} 2 (by decide +kernel)
include s h eq in
private theorem c608 : Cut (present s) (2^70 ||| 2^1569) 0 := pairCut s h eq 70 1569 469965384 (by decide +kernel)
include s h eq in
private theorem c609 : Cut (present s) (2^130 ||| 2^1569) 0 := pairCut s h eq 130 1569 269160459 (by decide +kernel)
include s h eq in
private theorem c610 : Cut (present s) (2^55 ||| 2^78 ||| 2^450 ||| 2^833 ||| 2^843 ||| 2^1060 ||| 2^1559) 0 := manyCut s h eq {55,78,450,833,843,1060,1559} {3,5} {2} 2 (by decide +kernel)
include s h eq in
private theorem c611 : Cut (present s) (2^857 ||| 2^1569) 0 := pairCut s h eq 857 1569 441980196 (by decide +kernel)
include s h eq in
private theorem c612 : Cut (present s) (2^509 ||| 2^511 ||| 2^1570 ||| 2^1641) 0 := manyCut s h eq {509,511,1570,1641} {2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c613 : Cut (present s) (2^509 ||| 2^511 ||| 2^1571 ||| 2^1641) 0 := manyCut s h eq {509,511,1571,1641} {2,4,6} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c614 : Cut (present s) (2^72 ||| 2^1558 ||| 2^1583) 0 := manyCut s h eq {72,1558,1583} {0,1,2} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c615 : Cut (present s) (2^153 ||| 2^1641) 0 := pairCut s h eq 153 1641 372252208 (by decide +kernel)
include s h eq in
private theorem c616 : Cut (present s) (2^55 ||| 2^78 ||| 2^450 ||| 2^511 ||| 2^831 ||| 2^845 ||| 2^1558) 0 := manyCut s h eq {55,78,450,511,831,845,1558} {0,3,5,6} {2} 3 (by decide +kernel)
include s h eq in
private theorem c617 : Cut (present s) (2^154 ||| 2^831 ||| 2^845 ||| 2^1060) 0 := manyCut s h eq {154,831,845,1060} {0,4,6} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c618 : Cut (present s) (2^55 ||| 2^78 ||| 2^450 ||| 2^511 ||| 2^833 ||| 2^843 ||| 2^1558) 0 := manyCut s h eq {55,78,450,511,833,843,1558} {0,3,5,6} {2} 3 (by decide +kernel)
include s h eq in
private theorem c619 : Cut (present s) (2^154 ||| 2^833 ||| 2^843 ||| 2^1060) 0 := manyCut s h eq {154,833,843,1060} {0,4,6} ∅ 0 (by decide +kernel)
include s h eq in
private theorem c620 : Cut (present s) (2^515 ||| 2^1569) 0 := pairCut s h eq 1569 515 269160459 (by decide +kernel)
include s h eq in
private theorem c621 : Cut (present s) (2^515 ||| 2^1581) 0 := pairCut s h eq 1581 515 269160459 (by decide +kernel)
include s h eq in
private theorem c622 : Cut (present s) (2^515 ||| 2^1570) 0 := pairCut s h eq 1570 515 269160459 (by decide +kernel)
include s h eq in
private theorem c623 : Cut (present s) (2^515 ||| 2^1582) 0 := pairCut s h eq 1582 515 269160459 (by decide +kernel)
include s h eq in
private theorem c624 : Cut (present s) (2^515 ||| 2^1571) 0 := pairCut s h eq 1571 515 269160459 (by decide +kernel)
include s h eq in
private theorem c625 : Cut (present s) (2^515 ||| 2^1583) 0 := pairCut s h eq 1583 515 269160459 (by decide +kernel)
include s h eq in
private theorem c626 : Cut (present s) (2^450 ||| 2^838 ||| 2^1557) 0 := manyCut s h eq {450,838,1557} {0,1,2,4} ∅ 1 (by decide +kernel)
include s h eq in
private theorem c627 : Cut (present s) (2^514 ||| 2^1569) 0 := pairCut s h eq 1569 514 269160459 (by decide +kernel)
include s h eq in
private theorem c628 : Cut (present s) (2^514 ||| 2^1581) 0 := pairCut s h eq 1581 514 269160459 (by decide +kernel)
include s h eq in
private theorem c629 : Cut (present s) (2^514 ||| 2^1570) 0 := pairCut s h eq 1570 514 269160459 (by decide +kernel)
include s h eq in
private theorem c630 : Cut (present s) (2^514 ||| 2^1582) 0 := pairCut s h eq 1582 514 269160459 (by decide +kernel)
include s h eq in
private theorem c631 : Cut (present s) (2^514 ||| 2^1571) 0 := pairCut s h eq 1571 514 269160459 (by decide +kernel)
include s h eq in
private theorem c632 : Cut (present s) (2^514 ||| 2^1583) 0 := pairCut s h eq 1583 514 269160459 (by decide +kernel)
include s h eq in
private theorem c633 : Cut (present s) (2^1653) 0 := propagate (add 1032 (c316 s h eq) (add 1035 (c319 s h eq) (add 915 (c284 s h eq) (add 801 (c262 s h eq) (add 807 (c265 s h eq) (add 936 (c291 s h eq) (add 1323 (c331 s h eq) (add 939 (c294 s h eq) (add 1233 (c329 s h eq) (add 849 (c271 s h eq) (add 852 (c274 s h eq) (add 1011 (c310 s h eq) (add 987 (c303 s h eq) (add 825 (c512 s h eq) (add 831 (c513 s h eq) (add 843 (c514 s h eq) (add 846 (c515 s h eq) (add 855 (c516 s h eq) (add 891 (c517 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c634 : Cut (present s) (2^511) (2^515 ||| 2^464 ||| 2^450) := propagate (add 518 (c209 s h eq) (add 2060 (c408 s h eq) (add 524 (c213 s h eq) (add 536 (c218 s h eq) (add 419 (c188 s h eq) (add 680 (c247 s h eq) (add 554 (c224 s h eq) (add 428 (c192 s h eq) (add 560 (c228 s h eq) (add 698 (c252 s h eq) (add 704 (c256 s h eq) (add 2051 (c407 s h eq) (add 608 (c237 s h eq) (add 500 (c205 s h eq) (add 491 (c201 s h eq) (add 516 (c207 s h eq) (add 519 (c210 s h eq) (add 648 (c242 s h eq) (add 522 (c211 s h eq) (add 525 (c214 s h eq) (add 654 (c243 s h eq) (add 531 (c215 s h eq) (add 405 (c185 s h eq) (add 534 (c216 s h eq) (add 537 (c219 s h eq) (add 540 (c220 s h eq) (add 417 (c186 s h eq) (add 546 (c221 s h eq) (add 675 (c244 s h eq) (add 1965 (c405 s h eq) (add 1323 (c331 s h eq) (add 678 (c245 s h eq) (add 423 (c189 s h eq) (add 552 (c222 s h eq) (add 681 (c248 s h eq) (add 426 (c190 s h eq) (add 555 (c225 s h eq) (add 684 (c249 s h eq) (add 429 (c193 s h eq) (add 558 (c226 s h eq) (add 561 (c229 s h eq) (add 564 (c230 s h eq) (add 696 (c250 s h eq) (add 441 (c194 s h eq) (add 570 (c231 s h eq) (add 699 (c253 s h eq) (add 702 (c254 s h eq) (add 705 (c257 s h eq) (add 708 (c258 s h eq) (add 585 (c232 s h eq) (add 459 (c195 s h eq) (add 1233 (c329 s h eq) (add 720 (c259 s h eq) (add 465 (c197 s h eq) (add 594 (c233 s h eq) (add 468 (c198 s h eq) (add 726 (c260 s h eq) (add 603 (c234 s h eq) (add 606 (c235 s h eq) (add 609 (c238 s h eq) (add 612 (c239 s h eq) (add 489 (c199 s h eq) (add 618 (c240 s h eq) (add 495 (c202 s h eq) (add 498 (c203 s h eq) (add 2037 (c406 s h eq) (add 501 (c206 s h eq) (add 630 (c241 s h eq) (add 512 (c518 s h eq) (add 462 (c519 s h eq) (add 510 (c521 s h eq) (add 509 (c2 s h) (add 507 (c524 s h eq) (add 513 (c525 s h eq) (add 474 (c523 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c635 : Cut (present s) (2^1581) 0 := propagate (add 517 (c208 s h eq) (add 523 (c212 s h eq) (add 535 (c217 s h eq) (add 418 (c187 s h eq) (add 679 (c246 s h eq) (add 553 (c223 s h eq) (add 427 (c191 s h eq) (add 1327 (c332 s h eq) (add 559 (c227 s h eq) (add 1282 (c330 s h eq) (add 697 (c251 s h eq) (add 703 (c255 s h eq) (add 463 (c196 s h eq) (add 607 (c236 s h eq) (add 490 (c200 s h eq) (add 499 (c204 s h eq) (add 518 (c209 s h eq) (add 2060 (c408 s h eq) (add 524 (c213 s h eq) (add 536 (c218 s h eq) (add 419 (c188 s h eq) (add 680 (c247 s h eq) (add 554 (c224 s h eq) (add 428 (c192 s h eq) (add 560 (c228 s h eq) (add 698 (c252 s h eq) (add 704 (c256 s h eq) (add 2051 (c407 s h eq) (add 608 (c237 s h eq) (add 500 (c205 s h eq) (add 491 (c201 s h eq) (add 516 (c207 s h eq) (add 519 (c210 s h eq) (add 648 (c242 s h eq) (add 522 (c211 s h eq) (add 525 (c214 s h eq) (add 654 (c243 s h eq) (add 531 (c215 s h eq) (add 405 (c185 s h eq) (add 534 (c216 s h eq) (add 537 (c219 s h eq) (add 540 (c220 s h eq) (add 417 (c186 s h eq) (add 546 (c221 s h eq) (add 675 (c244 s h eq) (add 1965 (c405 s h eq) (add 1323 (c331 s h eq) (add 678 (c245 s h eq) (add 423 (c189 s h eq) (add 552 (c222 s h eq) (add 681 (c248 s h eq) (add 426 (c190 s h eq) (add 555 (c225 s h eq) (add 684 (c249 s h eq) (add 429 (c193 s h eq) (add 558 (c226 s h eq) (add 561 (c229 s h eq) (add 564 (c230 s h eq) (add 696 (c250 s h eq) (add 441 (c194 s h eq) (add 570 (c231 s h eq) (add 699 (c253 s h eq) (add 702 (c254 s h eq) (add 705 (c257 s h eq) (add 708 (c258 s h eq) (add 585 (c232 s h eq) (add 459 (c195 s h eq) (add 1233 (c329 s h eq) (add 720 (c259 s h eq) (add 465 (c197 s h eq) (add 594 (c233 s h eq) (add 468 (c198 s h eq) (add 726 (c260 s h eq) (add 603 (c234 s h eq) (add 606 (c235 s h eq) (add 609 (c238 s h eq) (add 612 (c239 s h eq) (add 489 (c199 s h eq) (add 618 (c240 s h eq) (add 495 (c202 s h eq) (add 498 (c203 s h eq) (add 2037 (c406 s h eq) (add 501 (c206 s h eq) (add 630 (c241 s h eq) (add 464 (c417 s h eq) (add 450 (c426 s h eq) (add 515 (c621 s h eq) (add 514 (c628 s h eq) (add 511 (c634 s h eq) (add 508 (c1 s h) (add 509 (c413 s h eq) (add 462 (c414 s h eq) (add 507 (c420 s h eq) (add 513 (c422 s h eq) (add 512 (c2 s h) (add 474 (c424 s h eq) (add 510 (c425 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c636 : Cut (present s) (2^1655) 0 := propagate (add 1653 (c633 s h eq) (add 1575 (c333 s h eq) (add 1578 (c335 s h eq) (add 1965 (c405 s h eq) (add 1593 (c338 s h eq) (add 1599 (c341 s h eq) (add 1602 (c344 s h eq) (add 1605 (c347 s h eq) (add 1737 (c376 s h eq) (add 1743 (c379 s h eq) (add 1746 (c382 s h eq) (add 1749 (c385 s h eq) (add 2037 (c406 s h eq) (add 1647 (c357 s h eq) (add 1650 (c359 s h eq) (add 1581 (c635 s h eq) (add 1576 (c334 s h eq) (add 1579 (c336 s h eq) (add 2350 (c409 s h eq) (add 1594 (c339 s h eq) (add 1600 (c342 s h eq) (add 1603 (c345 s h eq) (add 1606 (c348 s h eq) (add 2374 (c410 s h eq) (add 1738 (c377 s h eq) (add 1744 (c380 s h eq) (add 1747 (c383 s h eq) (add 1750 (c386 s h eq) (add 1651 (c360 s h eq) (add 1648 (c358 s h eq) (add 1570 (c436 s h eq) (add 1642 (c466 s h eq) (add 1654 (c489 s h eq) (add 1569 (c500 s h eq) (add 1641 (c511 s h eq) (add 1557 (c6 s h) (add 1558 (c428 s h eq) (add 1582 (c7 s h) (add 0 (c440 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c637 : Cut (present s) (2^845 ||| 2^847) (2^891 ||| 2^855 ||| 2^825) := propagate (add 1032 (c316 s h eq) (add 1035 (c319 s h eq) (add 915 (c284 s h eq) (add 801 (c262 s h eq) (add 807 (c265 s h eq) (add 936 (c291 s h eq) (add 1323 (c331 s h eq) (add 939 (c294 s h eq) (add 1233 (c329 s h eq) (add 849 (c271 s h eq) (add 852 (c274 s h eq) (add 1011 (c310 s h eq) (add 987 (c303 s h eq) (add 846 (c456 s h eq) (add 843 (c460 s h eq) (add 831 (c457 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c638 : Cut (present s) (2^847) (2^893 ||| 2^891 ||| 2^857 ||| 2^855 ||| 2^848 ||| 2^827 ||| 2^825) := propagate (add 1034 (c318 s h eq) (add 1037 (c321 s h eq) (add 917 (c286 s h eq) (add 803 (c264 s h eq) (add 809 (c267 s h eq) (add 938 (c293 s h eq) (add 941 (c296 s h eq) (add 2387 (c411 s h eq) (add 851 (c273 s h eq) (add 854 (c276 s h eq) (add 2393 (c412 s h eq) (add 1013 (c312 s h eq) (add 989 (c305 s h eq) (add 1032 (c316 s h eq) (add 1035 (c319 s h eq) (add 915 (c284 s h eq) (add 801 (c262 s h eq) (add 807 (c265 s h eq) (add 936 (c291 s h eq) (add 1323 (c331 s h eq) (add 939 (c294 s h eq) (add 1233 (c329 s h eq) (add 849 (c271 s h eq) (add 852 (c274 s h eq) (add 1011 (c310 s h eq) (add 987 (c303 s h eq) (add 846 (c456 s h eq) (add 845 (c637 s h eq) (add 833 (c5 s h) (add 831 (c449 s h eq) (add 843 (c459 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c639 : Cut (present s) (2^1582) (2^1060 ||| 2^893 ||| 2^892 ||| 2^891 ||| 2^857 ||| 2^848 ||| 2^838 ||| 2^827 ||| 2^825) := propagate (add 901 (c282 s h eq) (add 904 (c283 s h eq) (add 1033 (c317 s h eq) (add 1036 (c320 s h eq) (add 1039 (c322 s h eq) (add 1042 (c323 s h eq) (add 916 (c285 s h eq) (add 1045 (c324 s h eq) (add 790 (c261 s h eq) (add 919 (c287 s h eq) (add 922 (c288 s h eq) (add 925 (c289 s h eq) (add 928 (c290 s h eq) (add 802 (c263 s h eq) (add 808 (c266 s h eq) (add 937 (c292 s h eq) (add 2350 (c409 s h eq) (add 811 (c268 s h eq) (add 940 (c295 s h eq) (add 1327 (c332 s h eq) (add 814 (c269 s h eq) (add 943 (c297 s h eq) (add 946 (c298 s h eq) (add 949 (c299 s h eq) (add 1282 (c330 s h eq) (add 952 (c300 s h eq) (add 1081 (c325 s h eq) (add 1084 (c326 s h eq) (add 835 (c270 s h eq) (add 2374 (c410 s h eq) (add 970 (c301 s h eq) (add 976 (c302 s h eq) (add 1105 (c327 s h eq) (add 850 (c272 s h eq) (add 1108 (c328 s h eq) (add 853 (c275 s h eq) (add 1021 (c315 s h eq) (add 859 (c277 s h eq) (add 988 (c304 s h eq) (add 862 (c278 s h eq) (add 991 (c306 s h eq) (add 994 (c307 s h eq) (add 997 (c308 s h eq) (add 1000 (c309 s h eq) (add 874 (c279 s h eq) (add 880 (c280 s h eq) (add 1012 (c311 s h eq) (add 1015 (c313 s h eq) (add 1018 (c314 s h eq) (add 895 (c281 s h eq) (add 1034 (c318 s h eq) (add 1037 (c321 s h eq) (add 917 (c286 s h eq) (add 803 (c264 s h eq) (add 809 (c267 s h eq) (add 938 (c293 s h eq) (add 941 (c296 s h eq) (add 2387 (c411 s h eq) (add 851 (c273 s h eq) (add 854 (c276 s h eq) (add 2393 (c412 s h eq) (add 1013 (c312 s h eq) (add 989 (c305 s h eq) (add 1032 (c316 s h eq) (add 1035 (c319 s h eq) (add 915 (c284 s h eq) (add 801 (c262 s h eq) (add 807 (c265 s h eq) (add 936 (c291 s h eq) (add 1323 (c331 s h eq) (add 939 (c294 s h eq) (add 1233 (c329 s h eq) (add 849 (c271 s h eq) (add 852 (c274 s h eq) (add 1011 (c310 s h eq) (add 987 (c303 s h eq) (add 898 (c445 s h eq) (add 856 (c443 s h eq) (add 832 (c442 s h eq) (add 826 (c441 s h eq) (add 855 (c437 s h eq) (add 847 (c638 s h eq) (add 844 (c4 s h) (add 843 (c447 s h eq) (add 845 (c448 s h eq) (add 833 (c5 s h) (add 831 (c449 s h eq) (add 846 (c453 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c640 : Cut (present s) (2^848 ||| 2^1582) (2^1060 ||| 2^892 ||| 2^891 ||| 2^838 ||| 2^825) := propagate (add 901 (c282 s h eq) (add 904 (c283 s h eq) (add 1033 (c317 s h eq) (add 1036 (c320 s h eq) (add 1039 (c322 s h eq) (add 1042 (c323 s h eq) (add 916 (c285 s h eq) (add 1045 (c324 s h eq) (add 790 (c261 s h eq) (add 919 (c287 s h eq) (add 922 (c288 s h eq) (add 925 (c289 s h eq) (add 928 (c290 s h eq) (add 802 (c263 s h eq) (add 808 (c266 s h eq) (add 937 (c292 s h eq) (add 2350 (c409 s h eq) (add 811 (c268 s h eq) (add 940 (c295 s h eq) (add 1327 (c332 s h eq) (add 814 (c269 s h eq) (add 943 (c297 s h eq) (add 946 (c298 s h eq) (add 949 (c299 s h eq) (add 1282 (c330 s h eq) (add 952 (c300 s h eq) (add 1081 (c325 s h eq) (add 1084 (c326 s h eq) (add 835 (c270 s h eq) (add 2374 (c410 s h eq) (add 970 (c301 s h eq) (add 976 (c302 s h eq) (add 1105 (c327 s h eq) (add 850 (c272 s h eq) (add 1108 (c328 s h eq) (add 853 (c275 s h eq) (add 1021 (c315 s h eq) (add 859 (c277 s h eq) (add 988 (c304 s h eq) (add 862 (c278 s h eq) (add 991 (c306 s h eq) (add 994 (c307 s h eq) (add 997 (c308 s h eq) (add 1000 (c309 s h eq) (add 874 (c279 s h eq) (add 880 (c280 s h eq) (add 1012 (c311 s h eq) (add 1015 (c313 s h eq) (add 1018 (c314 s h eq) (add 895 (c281 s h eq) (add 1032 (c316 s h eq) (add 1035 (c319 s h eq) (add 915 (c284 s h eq) (add 801 (c262 s h eq) (add 807 (c265 s h eq) (add 936 (c291 s h eq) (add 1323 (c331 s h eq) (add 939 (c294 s h eq) (add 1233 (c329 s h eq) (add 849 (c271 s h eq) (add 852 (c274 s h eq) (add 1011 (c310 s h eq) (add 987 (c303 s h eq) (add 898 (c445 s h eq) (add 856 (c443 s h eq) (add 832 (c442 s h eq) (add 826 (c441 s h eq) (add 855 (c437 s h eq) (add 846 (c454 s h eq) (add 847 (c458 s h eq) (add 844 (c4 s h) (add 843 (c447 s h eq) (add 831 (c450 s h eq) (add 0 (c3 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c641 : Cut (present s) (2^1582) (2^1060 ||| 2^893 ||| 2^892 ||| 2^891 ||| 2^838 ||| 2^827 ||| 2^825) := propagate (add 901 (c282 s h eq) (add 904 (c283 s h eq) (add 1033 (c317 s h eq) (add 1036 (c320 s h eq) (add 1039 (c322 s h eq) (add 1042 (c323 s h eq) (add 916 (c285 s h eq) (add 1045 (c324 s h eq) (add 790 (c261 s h eq) (add 919 (c287 s h eq) (add 922 (c288 s h eq) (add 925 (c289 s h eq) (add 928 (c290 s h eq) (add 802 (c263 s h eq) (add 808 (c266 s h eq) (add 937 (c292 s h eq) (add 2350 (c409 s h eq) (add 811 (c268 s h eq) (add 940 (c295 s h eq) (add 1327 (c332 s h eq) (add 814 (c269 s h eq) (add 943 (c297 s h eq) (add 946 (c298 s h eq) (add 949 (c299 s h eq) (add 1282 (c330 s h eq) (add 952 (c300 s h eq) (add 1081 (c325 s h eq) (add 1084 (c326 s h eq) (add 835 (c270 s h eq) (add 2374 (c410 s h eq) (add 970 (c301 s h eq) (add 976 (c302 s h eq) (add 1105 (c327 s h eq) (add 850 (c272 s h eq) (add 1108 (c328 s h eq) (add 853 (c275 s h eq) (add 1021 (c315 s h eq) (add 859 (c277 s h eq) (add 988 (c304 s h eq) (add 862 (c278 s h eq) (add 991 (c306 s h eq) (add 994 (c307 s h eq) (add 997 (c308 s h eq) (add 1000 (c309 s h eq) (add 874 (c279 s h eq) (add 880 (c280 s h eq) (add 1012 (c311 s h eq) (add 1015 (c313 s h eq) (add 1018 (c314 s h eq) (add 895 (c281 s h eq) (add 1032 (c316 s h eq) (add 1035 (c319 s h eq) (add 915 (c284 s h eq) (add 801 (c262 s h eq) (add 807 (c265 s h eq) (add 936 (c291 s h eq) (add 1323 (c331 s h eq) (add 939 (c294 s h eq) (add 1233 (c329 s h eq) (add 849 (c271 s h eq) (add 852 (c274 s h eq) (add 1011 (c310 s h eq) (add 987 (c303 s h eq) (add 855 (c437 s h eq) (add 826 (c441 s h eq) (add 832 (c442 s h eq) (add 856 (c443 s h eq) (add 898 (c445 s h eq) (add 848 (c640 s h eq) (add 857 (c639 s h eq) (add 831 (c451 s h eq) (add 844 (c455 s h eq) (add 843 (c461 s h eq) (add 847 (c4 s h) (add 846 (c3 s h) (add 0 (c456 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c642 : Cut (present s) (2^847) (2^893 ||| 2^891 ||| 2^855 ||| 2^827 ||| 2^825) := propagate (add 1032 (c316 s h eq) (add 1035 (c319 s h eq) (add 915 (c284 s h eq) (add 801 (c262 s h eq) (add 807 (c265 s h eq) (add 936 (c291 s h eq) (add 1323 (c331 s h eq) (add 939 (c294 s h eq) (add 1233 (c329 s h eq) (add 849 (c271 s h eq) (add 852 (c274 s h eq) (add 1011 (c310 s h eq) (add 987 (c303 s h eq) (add 846 (c456 s h eq) (add 848 (c458 s h eq) (add 857 (c638 s h eq) (add 831 (c451 s h eq) (add 843 (c461 s h eq) (add 0 (c3 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c643 : Cut (present s) (2^508 ||| 2^512 ||| 2^898) (2^1654 ||| 2^1642 ||| 2^1641 ||| 2^1583) := propagate (add 1653 (c633 s h eq) (add 1581 (c635 s h eq) (add 1575 (c333 s h eq) (add 1578 (c335 s h eq) (add 1965 (c405 s h eq) (add 1593 (c338 s h eq) (add 1599 (c341 s h eq) (add 1602 (c344 s h eq) (add 1605 (c347 s h eq) (add 1737 (c376 s h eq) (add 1743 (c379 s h eq) (add 1746 (c382 s h eq) (add 1749 (c385 s h eq) (add 2037 (c406 s h eq) (add 1647 (c357 s h eq) (add 1650 (c359 s h eq) (add 1576 (c334 s h eq) (add 1579 (c336 s h eq) (add 2350 (c409 s h eq) (add 1594 (c339 s h eq) (add 1600 (c342 s h eq) (add 1603 (c345 s h eq) (add 1606 (c348 s h eq) (add 2374 (c410 s h eq) (add 1738 (c377 s h eq) (add 1744 (c380 s h eq) (add 1747 (c383 s h eq) (add 1750 (c386 s h eq) (add 1651 (c360 s h eq) (add 1648 (c358 s h eq) (add 1664 (c363 s h eq) (add 1667 (c364 s h eq) (add 1796 (c399 s h eq) (add 1670 (c365 s h eq) (add 1673 (c366 s h eq) (add 2060 (c408 s h eq) (add 1676 (c367 s h eq) (add 1679 (c368 s h eq) (add 1685 (c369 s h eq) (add 1688 (c370 s h eq) (add 1691 (c371 s h eq) (add 1694 (c372 s h eq) (add 1697 (c373 s h eq) (add 1700 (c374 s h eq) (add 1829 (c400 s h eq) (add 1703 (c375 s h eq) (add 1832 (c401 s h eq) (add 1835 (c402 s h eq) (add 1580 (c337 s h eq) (add 1838 (c403 s h eq) (add 1841 (c404 s h eq) (add 1595 (c340 s h eq) (add 1601 (c343 s h eq) (add 1604 (c346 s h eq) (add 1607 (c349 s h eq) (add 1739 (c378 s h eq) (add 1613 (c350 s h eq) (add 2387 (c411 s h eq) (add 1616 (c351 s h eq) (add 1745 (c381 s h eq) (add 2051 (c407 s h eq) (add 1619 (c352 s h eq) (add 1748 (c384 s h eq) (add 1622 (c353 s h eq) (add 1751 (c387 s h eq) (add 2393 (c412 s h eq) (add 1625 (c354 s h eq) (add 1628 (c355 s h eq) (add 1757 (c388 s h eq) (add 1631 (c356 s h eq) (add 1760 (c389 s h eq) (add 1763 (c390 s h eq) (add 1766 (c391 s h eq) (add 1769 (c392 s h eq) (add 1655 (c636 s h eq) (add 1772 (c393 s h eq) (add 1775 (c394 s h eq) (add 1790 (c398 s h eq) (add 1652 (c361 s h eq) (add 1781 (c395 s h eq) (add 1787 (c397 s h eq) (add 1784 (c396 s h eq) (add 1661 (c362 s h eq) (add 825 (c415 s h eq) (add 827 (c416 s h eq) (add 838 (c427 s h eq) (add 892 (c444 s h eq) (add 1060 (c472 s h eq) (add 891 (c438 s h eq) (add 893 (c452 s h eq) (add 1582 (c641 s h eq) (add 1571 (c491 s h eq) (add 1569 (c503 s h eq) (add 1557 (c6 s h) (add 1558 (c428 s h eq) (add 1559 (c429 s h eq) (add 1570 (c7 s h) (add 1577 (c432 s h eq) (add 1643 (c434 s h eq) (add 1649 (c435 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c644 : Cut (present s) (2^450 ||| 2^826) (2^893 ||| 2^891 ||| 2^855 ||| 2^827 ||| 2^825) := propagate (add 1032 (c316 s h eq) (add 1035 (c319 s h eq) (add 915 (c284 s h eq) (add 801 (c262 s h eq) (add 807 (c265 s h eq) (add 936 (c291 s h eq) (add 1323 (c331 s h eq) (add 939 (c294 s h eq) (add 1233 (c329 s h eq) (add 849 (c271 s h eq) (add 852 (c274 s h eq) (add 1011 (c310 s h eq) (add 987 (c303 s h eq) (add 1034 (c318 s h eq) (add 1037 (c321 s h eq) (add 917 (c286 s h eq) (add 803 (c264 s h eq) (add 809 (c267 s h eq) (add 938 (c293 s h eq) (add 941 (c296 s h eq) (add 2387 (c411 s h eq) (add 851 (c273 s h eq) (add 854 (c276 s h eq) (add 2393 (c412 s h eq) (add 1013 (c312 s h eq) (add 989 (c305 s h eq) (add 831 (c468 s h eq) (add 848 (c473 s h eq) (add 833 (c476 s h eq) (add 846 (c482 s h eq) (add 843 (c3 s h) (add 845 (c460 s h eq) (add 857 (c461 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c645 : Cut (present s) (2^832 ||| 2^843) (2^893 ||| 2^827) := propagate (add 1034 (c318 s h eq) (add 1037 (c321 s h eq) (add 917 (c286 s h eq) (add 803 (c264 s h eq) (add 809 (c267 s h eq) (add 938 (c293 s h eq) (add 941 (c296 s h eq) (add 2387 (c411 s h eq) (add 851 (c273 s h eq) (add 854 (c276 s h eq) (add 2393 (c412 s h eq) (add 1013 (c312 s h eq) (add 989 (c305 s h eq) (add 857 (c492 s h eq) (add 833 (c477 s h eq) (add 845 (c460 s h eq) (add 848 (c479 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c646 : Cut (present s) (2^832) (2^893 ||| 2^891 ||| 2^855 ||| 2^827 ||| 2^825) := propagate (add 1032 (c316 s h eq) (add 1035 (c319 s h eq) (add 915 (c284 s h eq) (add 801 (c262 s h eq) (add 807 (c265 s h eq) (add 936 (c291 s h eq) (add 1323 (c331 s h eq) (add 939 (c294 s h eq) (add 1233 (c329 s h eq) (add 849 (c271 s h eq) (add 852 (c274 s h eq) (add 1011 (c310 s h eq) (add 987 (c303 s h eq) (add 1034 (c318 s h eq) (add 1037 (c321 s h eq) (add 917 (c286 s h eq) (add 803 (c264 s h eq) (add 809 (c267 s h eq) (add 938 (c293 s h eq) (add 941 (c296 s h eq) (add 2387 (c411 s h eq) (add 851 (c273 s h eq) (add 854 (c276 s h eq) (add 2393 (c412 s h eq) (add 1013 (c312 s h eq) (add 989 (c305 s h eq) (add 831 (c469 s h eq) (add 833 (c477 s h eq) (add 857 (c492 s h eq) (add 843 (c645 s h eq) (add 846 (c3 s h) (add 848 (c454 s h eq) (add 845 (c484 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c647 : Cut (present s) (2^844 ||| 2^846) (2^893 ||| 2^827) := propagate (add 1034 (c318 s h eq) (add 1037 (c321 s h eq) (add 917 (c286 s h eq) (add 803 (c264 s h eq) (add 809 (c267 s h eq) (add 938 (c293 s h eq) (add 941 (c296 s h eq) (add 2387 (c411 s h eq) (add 851 (c273 s h eq) (add 854 (c276 s h eq) (add 2393 (c412 s h eq) (add 1013 (c312 s h eq) (add 989 (c305 s h eq) (add 857 (c455 s h eq) (add 845 (c448 s h eq) (add 848 (c454 s h eq) (add 833 (c453 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c648 : Cut (present s) (2^844) (2^893 ||| 2^891 ||| 2^855 ||| 2^827 ||| 2^825) := propagate (add 1032 (c316 s h eq) (add 1035 (c319 s h eq) (add 915 (c284 s h eq) (add 801 (c262 s h eq) (add 807 (c265 s h eq) (add 936 (c291 s h eq) (add 1323 (c331 s h eq) (add 939 (c294 s h eq) (add 1233 (c329 s h eq) (add 849 (c271 s h eq) (add 852 (c274 s h eq) (add 1011 (c310 s h eq) (add 987 (c303 s h eq) (add 1034 (c318 s h eq) (add 1037 (c321 s h eq) (add 917 (c286 s h eq) (add 803 (c264 s h eq) (add 809 (c267 s h eq) (add 938 (c293 s h eq) (add 941 (c296 s h eq) (add 2387 (c411 s h eq) (add 851 (c273 s h eq) (add 854 (c276 s h eq) (add 2393 (c412 s h eq) (add 1013 (c312 s h eq) (add 989 (c305 s h eq) (add 843 (c447 s h eq) (add 845 (c448 s h eq) (add 857 (c455 s h eq) (add 846 (c647 s h eq) (add 831 (c3 s h) (add 833 (c449 s h eq) (add 848 (c450 s h eq) (add 0 (c5 s h) (nil (present s)))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c649 : Cut (present s) (2^450) (2^1060 ||| 2^898 ||| 2^893 ||| 2^892 ||| 2^891 ||| 2^855 ||| 2^838 ||| 2^827 ||| 2^825) := propagate (add 901 (c282 s h eq) (add 904 (c283 s h eq) (add 1033 (c317 s h eq) (add 1036 (c320 s h eq) (add 1039 (c322 s h eq) (add 1042 (c323 s h eq) (add 916 (c285 s h eq) (add 1045 (c324 s h eq) (add 790 (c261 s h eq) (add 919 (c287 s h eq) (add 922 (c288 s h eq) (add 925 (c289 s h eq) (add 928 (c290 s h eq) (add 802 (c263 s h eq) (add 808 (c266 s h eq) (add 937 (c292 s h eq) (add 2350 (c409 s h eq) (add 811 (c268 s h eq) (add 940 (c295 s h eq) (add 1327 (c332 s h eq) (add 814 (c269 s h eq) (add 943 (c297 s h eq) (add 946 (c298 s h eq) (add 949 (c299 s h eq) (add 1282 (c330 s h eq) (add 952 (c300 s h eq) (add 1081 (c325 s h eq) (add 1084 (c326 s h eq) (add 835 (c270 s h eq) (add 2374 (c410 s h eq) (add 970 (c301 s h eq) (add 976 (c302 s h eq) (add 1105 (c327 s h eq) (add 850 (c272 s h eq) (add 1108 (c328 s h eq) (add 853 (c275 s h eq) (add 1021 (c315 s h eq) (add 859 (c277 s h eq) (add 988 (c304 s h eq) (add 862 (c278 s h eq) (add 991 (c306 s h eq) (add 994 (c307 s h eq) (add 997 (c308 s h eq) (add 1000 (c309 s h eq) (add 874 (c279 s h eq) (add 880 (c280 s h eq) (add 1012 (c311 s h eq) (add 1015 (c313 s h eq) (add 1018 (c314 s h eq) (add 895 (c281 s h eq) (add 1032 (c316 s h eq) (add 1035 (c319 s h eq) (add 915 (c284 s h eq) (add 801 (c262 s h eq) (add 807 (c265 s h eq) (add 936 (c291 s h eq) (add 1323 (c331 s h eq) (add 939 (c294 s h eq) (add 1233 (c329 s h eq) (add 849 (c271 s h eq) (add 852 (c274 s h eq) (add 1011 (c310 s h eq) (add 987 (c303 s h eq) (add 1034 (c318 s h eq) (add 1037 (c321 s h eq) (add 917 (c286 s h eq) (add 803 (c264 s h eq) (add 809 (c267 s h eq) (add 938 (c293 s h eq) (add 941 (c296 s h eq) (add 2387 (c411 s h eq) (add 851 (c273 s h eq) (add 854 (c276 s h eq) (add 2393 (c412 s h eq) (add 1013 (c312 s h eq) (add 989 (c305 s h eq) (add 847 (c642 s h eq) (add 826 (c644 s h eq) (add 832 (c646 s h eq) (add 844 (c648 s h eq) (add 856 (c4 s h) (add 845 (c470 s h eq) (add 831 (c474 s h eq) (add 833 (c478 s h eq) (add 843 (c480 s h eq) (add 857 (c493 s h eq) (add 846 (c3 s h) (add 848 (c5 s h) (add 0 (c454 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c650 : Cut (present s) (2^450 ||| 2^508 ||| 2^512) (2^1654 ||| 2^1642 ||| 2^1641 ||| 2^1583) := propagate (add 1576 (c334 s h eq) (add 1579 (c336 s h eq) (add 2350 (c409 s h eq) (add 1594 (c339 s h eq) (add 1600 (c342 s h eq) (add 1603 (c345 s h eq) (add 1606 (c348 s h eq) (add 2374 (c410 s h eq) (add 1738 (c377 s h eq) (add 1744 (c380 s h eq) (add 1747 (c383 s h eq) (add 1750 (c386 s h eq) (add 1651 (c360 s h eq) (add 1648 (c358 s h eq) (add 1653 (c633 s h eq) (add 1581 (c635 s h eq) (add 1575 (c333 s h eq) (add 1578 (c335 s h eq) (add 1965 (c405 s h eq) (add 1593 (c338 s h eq) (add 1599 (c341 s h eq) (add 1602 (c344 s h eq) (add 1605 (c347 s h eq) (add 1737 (c376 s h eq) (add 1743 (c379 s h eq) (add 1746 (c382 s h eq) (add 1749 (c385 s h eq) (add 2037 (c406 s h eq) (add 1647 (c357 s h eq) (add 1650 (c359 s h eq) (add 825 (c415 s h eq) (add 827 (c416 s h eq) (add 838 (c427 s h eq) (add 892 (c444 s h eq) (add 1060 (c472 s h eq) (add 891 (c438 s h eq) (add 893 (c452 s h eq) (add 1582 (c641 s h eq) (add 898 (c643 s h eq) (add 855 (c649 s h eq) (add 1570 (c430 s h eq) (add 1569 (c502 s h eq) (add 1558 (c7 s h) (add 1557 (c6 s h) (add 0 (c428 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c651 : Cut (present s) (2^450 ||| 2^508 ||| 2^512) (2^1654 ||| 2^1642 ||| 2^1583) := propagate (add 1576 (c334 s h eq) (add 1579 (c336 s h eq) (add 2350 (c409 s h eq) (add 1594 (c339 s h eq) (add 1600 (c342 s h eq) (add 1603 (c345 s h eq) (add 1606 (c348 s h eq) (add 2374 (c410 s h eq) (add 1738 (c377 s h eq) (add 1744 (c380 s h eq) (add 1747 (c383 s h eq) (add 1750 (c386 s h eq) (add 1651 (c360 s h eq) (add 1648 (c358 s h eq) (add 1664 (c363 s h eq) (add 1667 (c364 s h eq) (add 1796 (c399 s h eq) (add 1670 (c365 s h eq) (add 1673 (c366 s h eq) (add 2060 (c408 s h eq) (add 1676 (c367 s h eq) (add 1679 (c368 s h eq) (add 1685 (c369 s h eq) (add 1688 (c370 s h eq) (add 1691 (c371 s h eq) (add 1694 (c372 s h eq) (add 1697 (c373 s h eq) (add 1700 (c374 s h eq) (add 1829 (c400 s h eq) (add 1703 (c375 s h eq) (add 1832 (c401 s h eq) (add 1835 (c402 s h eq) (add 1580 (c337 s h eq) (add 1838 (c403 s h eq) (add 1841 (c404 s h eq) (add 1595 (c340 s h eq) (add 1601 (c343 s h eq) (add 1604 (c346 s h eq) (add 1607 (c349 s h eq) (add 1739 (c378 s h eq) (add 1613 (c350 s h eq) (add 2387 (c411 s h eq) (add 1616 (c351 s h eq) (add 1745 (c381 s h eq) (add 2051 (c407 s h eq) (add 1619 (c352 s h eq) (add 1748 (c384 s h eq) (add 1622 (c353 s h eq) (add 1751 (c387 s h eq) (add 2393 (c412 s h eq) (add 1625 (c354 s h eq) (add 1628 (c355 s h eq) (add 1757 (c388 s h eq) (add 1631 (c356 s h eq) (add 1760 (c389 s h eq) (add 1763 (c390 s h eq) (add 1766 (c391 s h eq) (add 1769 (c392 s h eq) (add 1655 (c636 s h eq) (add 1772 (c393 s h eq) (add 1775 (c394 s h eq) (add 1790 (c398 s h eq) (add 1652 (c361 s h eq) (add 1781 (c395 s h eq) (add 1787 (c397 s h eq) (add 1784 (c396 s h eq) (add 1661 (c362 s h eq) (add 825 (c415 s h eq) (add 827 (c416 s h eq) (add 838 (c427 s h eq) (add 892 (c444 s h eq) (add 1060 (c472 s h eq) (add 891 (c438 s h eq) (add 893 (c452 s h eq) (add 1582 (c641 s h eq) (add 1641 (c650 s h eq) (add 1570 (c504 s h eq) (add 1571 (c507 s h eq) (add 1577 (c508 s h eq) (add 1643 (c509 s h eq) (add 1649 (c510 s h eq) (add 1558 (c7 s h) (add 1559 (c8 s h) (add 0 (c501 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c652 : Cut (present s) (2^508 ||| 2^512 ||| 2^1642) (2^1583) := propagate (add 1664 (c363 s h eq) (add 1667 (c364 s h eq) (add 1796 (c399 s h eq) (add 1670 (c365 s h eq) (add 1673 (c366 s h eq) (add 2060 (c408 s h eq) (add 1676 (c367 s h eq) (add 1679 (c368 s h eq) (add 1685 (c369 s h eq) (add 1688 (c370 s h eq) (add 1691 (c371 s h eq) (add 1694 (c372 s h eq) (add 1697 (c373 s h eq) (add 1700 (c374 s h eq) (add 1829 (c400 s h eq) (add 1703 (c375 s h eq) (add 1832 (c401 s h eq) (add 1835 (c402 s h eq) (add 1580 (c337 s h eq) (add 1838 (c403 s h eq) (add 1841 (c404 s h eq) (add 1595 (c340 s h eq) (add 1601 (c343 s h eq) (add 1604 (c346 s h eq) (add 1607 (c349 s h eq) (add 1739 (c378 s h eq) (add 1613 (c350 s h eq) (add 2387 (c411 s h eq) (add 1616 (c351 s h eq) (add 1745 (c381 s h eq) (add 2051 (c407 s h eq) (add 1619 (c352 s h eq) (add 1748 (c384 s h eq) (add 1622 (c353 s h eq) (add 1751 (c387 s h eq) (add 2393 (c412 s h eq) (add 1625 (c354 s h eq) (add 1628 (c355 s h eq) (add 1757 (c388 s h eq) (add 1631 (c356 s h eq) (add 1760 (c389 s h eq) (add 1763 (c390 s h eq) (add 1766 (c391 s h eq) (add 1769 (c392 s h eq) (add 1655 (c636 s h eq) (add 1772 (c393 s h eq) (add 1775 (c394 s h eq) (add 1790 (c398 s h eq) (add 1652 (c361 s h eq) (add 1781 (c395 s h eq) (add 1787 (c397 s h eq) (add 1784 (c396 s h eq) (add 1661 (c362 s h eq) (add 1653 (c633 s h eq) (add 1581 (c635 s h eq) (add 1575 (c333 s h eq) (add 1578 (c335 s h eq) (add 1965 (c405 s h eq) (add 1593 (c338 s h eq) (add 1599 (c341 s h eq) (add 1602 (c344 s h eq) (add 1605 (c347 s h eq) (add 1737 (c376 s h eq) (add 1743 (c379 s h eq) (add 1746 (c382 s h eq) (add 1749 (c385 s h eq) (add 2037 (c406 s h eq) (add 1647 (c357 s h eq) (add 1650 (c359 s h eq) (add 1571 (c462 s h eq) (add 1577 (c463 s h eq) (add 1643 (c464 s h eq) (add 1649 (c465 s h eq) (add 1641 (c505 s h eq) (add 1569 (c495 s h eq) (add 1559 (c8 s h) (add 1557 (c6 s h) (add 0 (c429 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c653 : Cut (present s) (2^450 ||| 2^1569) (2^1060 ||| 2^893 ||| 2^892 ||| 2^891 ||| 2^838 ||| 2^827 ||| 2^825) := propagate (add 855 (c502 s h eq) (add 898 (c503 s h eq) (add 0 (c649 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c654 : Cut (present s) (2^450 ||| 2^1571) (2^1060 ||| 2^893 ||| 2^892 ||| 2^891 ||| 2^838 ||| 2^827 ||| 2^825) := propagate (add 855 (c490 s h eq) (add 898 (c491 s h eq) (add 0 (c649 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c655 : Cut (present s) (2^512) (2^1583 ||| 2^514 ||| 2^513) := propagate (add 517 (c208 s h eq) (add 523 (c212 s h eq) (add 535 (c217 s h eq) (add 418 (c187 s h eq) (add 679 (c246 s h eq) (add 553 (c223 s h eq) (add 427 (c191 s h eq) (add 1327 (c332 s h eq) (add 559 (c227 s h eq) (add 1282 (c330 s h eq) (add 697 (c251 s h eq) (add 703 (c255 s h eq) (add 463 (c196 s h eq) (add 607 (c236 s h eq) (add 490 (c200 s h eq) (add 499 (c204 s h eq) (add 516 (c207 s h eq) (add 519 (c210 s h eq) (add 648 (c242 s h eq) (add 522 (c211 s h eq) (add 525 (c214 s h eq) (add 654 (c243 s h eq) (add 531 (c215 s h eq) (add 405 (c185 s h eq) (add 534 (c216 s h eq) (add 537 (c219 s h eq) (add 540 (c220 s h eq) (add 417 (c186 s h eq) (add 546 (c221 s h eq) (add 675 (c244 s h eq) (add 1323 (c331 s h eq) (add 678 (c245 s h eq) (add 423 (c189 s h eq) (add 552 (c222 s h eq) (add 681 (c248 s h eq) (add 426 (c190 s h eq) (add 555 (c225 s h eq) (add 684 (c249 s h eq) (add 429 (c193 s h eq) (add 558 (c226 s h eq) (add 561 (c229 s h eq) (add 564 (c230 s h eq) (add 696 (c250 s h eq) (add 441 (c194 s h eq) (add 570 (c231 s h eq) (add 699 (c253 s h eq) (add 702 (c254 s h eq) (add 705 (c257 s h eq) (add 708 (c258 s h eq) (add 585 (c232 s h eq) (add 459 (c195 s h eq) (add 1233 (c329 s h eq) (add 720 (c259 s h eq) (add 465 (c197 s h eq) (add 594 (c233 s h eq) (add 468 (c198 s h eq) (add 726 (c260 s h eq) (add 603 (c234 s h eq) (add 606 (c235 s h eq) (add 609 (c238 s h eq) (add 612 (c239 s h eq) (add 489 (c199 s h eq) (add 618 (c240 s h eq) (add 495 (c202 s h eq) (add 498 (c203 s h eq) (add 501 (c206 s h eq) (add 630 (c241 s h eq) (add 1653 (c633 s h eq) (add 1581 (c635 s h eq) (add 1575 (c333 s h eq) (add 1578 (c335 s h eq) (add 1965 (c405 s h eq) (add 1593 (c338 s h eq) (add 1599 (c341 s h eq) (add 1602 (c344 s h eq) (add 1605 (c347 s h eq) (add 1737 (c376 s h eq) (add 1743 (c379 s h eq) (add 1746 (c382 s h eq) (add 1749 (c385 s h eq) (add 2037 (c406 s h eq) (add 1647 (c357 s h eq) (add 1650 (c359 s h eq) (add 1664 (c363 s h eq) (add 1667 (c364 s h eq) (add 1796 (c399 s h eq) (add 1670 (c365 s h eq) (add 1673 (c366 s h eq) (add 2060 (c408 s h eq) (add 1676 (c367 s h eq) (add 1679 (c368 s h eq) (add 1685 (c369 s h eq) (add 1688 (c370 s h eq) (add 1691 (c371 s h eq) (add 1694 (c372 s h eq) (add 1697 (c373 s h eq) (add 1700 (c374 s h eq) (add 1829 (c400 s h eq) (add 1703 (c375 s h eq) (add 1832 (c401 s h eq) (add 1835 (c402 s h eq) (add 1580 (c337 s h eq) (add 1838 (c403 s h eq) (add 1841 (c404 s h eq) (add 1595 (c340 s h eq) (add 1601 (c343 s h eq) (add 1604 (c346 s h eq) (add 1607 (c349 s h eq) (add 1739 (c378 s h eq) (add 1613 (c350 s h eq) (add 2387 (c411 s h eq) (add 1616 (c351 s h eq) (add 1745 (c381 s h eq) (add 2051 (c407 s h eq) (add 1619 (c352 s h eq) (add 1748 (c384 s h eq) (add 1622 (c353 s h eq) (add 1751 (c387 s h eq) (add 2393 (c412 s h eq) (add 1625 (c354 s h eq) (add 1628 (c355 s h eq) (add 1757 (c388 s h eq) (add 1631 (c356 s h eq) (add 1760 (c389 s h eq) (add 1763 (c390 s h eq) (add 1766 (c391 s h eq) (add 1769 (c392 s h eq) (add 1655 (c636 s h eq) (add 1772 (c393 s h eq) (add 1775 (c394 s h eq) (add 1790 (c398 s h eq) (add 1652 (c361 s h eq) (add 1781 (c395 s h eq) (add 1787 (c397 s h eq) (add 1784 (c396 s h eq) (add 1661 (c362 s h eq) (add 462 (c423 s h eq) (add 510 (c425 s h eq) (add 511 (c518 s h eq) (add 508 (c1 s h) (add 825 (c415 s h eq) (add 827 (c416 s h eq) (add 507 (c420 s h eq) (add 838 (c427 s h eq) (add 892 (c444 s h eq) (add 1060 (c472 s h eq) (add 474 (c424 s h eq) (add 891 (c438 s h eq) (add 893 (c452 s h eq) (add 450 (c0 s h) (add 1642 (c652 s h eq) (add 1654 (c651 s h eq) (add 1643 (c487 s h eq) (add 1649 (c488 s h eq) (add 1641 (c506 s h eq) (add 1569 (c653 s h eq) (add 1557 (c6 s h) (add 1559 (c429 s h eq) (add 1571 (c654 s h eq) (add 1577 (c485 s h eq) (add 0 (c8 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c656 : Cut (present s) (2^508) (2^515 ||| 2^513 ||| 2^512) := propagate (add 518 (c209 s h eq) (add 2060 (c408 s h eq) (add 524 (c213 s h eq) (add 536 (c218 s h eq) (add 419 (c188 s h eq) (add 680 (c247 s h eq) (add 554 (c224 s h eq) (add 428 (c192 s h eq) (add 560 (c228 s h eq) (add 698 (c252 s h eq) (add 704 (c256 s h eq) (add 2051 (c407 s h eq) (add 608 (c237 s h eq) (add 500 (c205 s h eq) (add 491 (c201 s h eq) (add 516 (c207 s h eq) (add 519 (c210 s h eq) (add 648 (c242 s h eq) (add 522 (c211 s h eq) (add 525 (c214 s h eq) (add 654 (c243 s h eq) (add 531 (c215 s h eq) (add 405 (c185 s h eq) (add 534 (c216 s h eq) (add 537 (c219 s h eq) (add 540 (c220 s h eq) (add 417 (c186 s h eq) (add 546 (c221 s h eq) (add 675 (c244 s h eq) (add 1965 (c405 s h eq) (add 1323 (c331 s h eq) (add 678 (c245 s h eq) (add 423 (c189 s h eq) (add 552 (c222 s h eq) (add 681 (c248 s h eq) (add 426 (c190 s h eq) (add 555 (c225 s h eq) (add 684 (c249 s h eq) (add 429 (c193 s h eq) (add 558 (c226 s h eq) (add 561 (c229 s h eq) (add 564 (c230 s h eq) (add 696 (c250 s h eq) (add 441 (c194 s h eq) (add 570 (c231 s h eq) (add 699 (c253 s h eq) (add 702 (c254 s h eq) (add 705 (c257 s h eq) (add 708 (c258 s h eq) (add 585 (c232 s h eq) (add 459 (c195 s h eq) (add 1233 (c329 s h eq) (add 720 (c259 s h eq) (add 465 (c197 s h eq) (add 594 (c233 s h eq) (add 468 (c198 s h eq) (add 726 (c260 s h eq) (add 603 (c234 s h eq) (add 606 (c235 s h eq) (add 609 (c238 s h eq) (add 612 (c239 s h eq) (add 489 (c199 s h eq) (add 618 (c240 s h eq) (add 495 (c202 s h eq) (add 498 (c203 s h eq) (add 2037 (c406 s h eq) (add 501 (c206 s h eq) (add 630 (c241 s h eq) (add 509 (c413 s h eq) (add 462 (c414 s h eq) (add 507 (c420 s h eq) (add 464 (c2 s h) (add 450 (c418 s h eq) (add 474 (c419 s h eq) (add 510 (c421 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c657 : Cut (present s) (2^511) (2^515 ||| 2^513 ||| 2^450) := propagate (add 516 (c207 s h eq) (add 519 (c210 s h eq) (add 648 (c242 s h eq) (add 522 (c211 s h eq) (add 525 (c214 s h eq) (add 654 (c243 s h eq) (add 531 (c215 s h eq) (add 405 (c185 s h eq) (add 534 (c216 s h eq) (add 537 (c219 s h eq) (add 540 (c220 s h eq) (add 417 (c186 s h eq) (add 546 (c221 s h eq) (add 675 (c244 s h eq) (add 1965 (c405 s h eq) (add 1323 (c331 s h eq) (add 678 (c245 s h eq) (add 423 (c189 s h eq) (add 552 (c222 s h eq) (add 681 (c248 s h eq) (add 426 (c190 s h eq) (add 555 (c225 s h eq) (add 684 (c249 s h eq) (add 429 (c193 s h eq) (add 558 (c226 s h eq) (add 561 (c229 s h eq) (add 564 (c230 s h eq) (add 696 (c250 s h eq) (add 441 (c194 s h eq) (add 570 (c231 s h eq) (add 699 (c253 s h eq) (add 702 (c254 s h eq) (add 705 (c257 s h eq) (add 708 (c258 s h eq) (add 585 (c232 s h eq) (add 459 (c195 s h eq) (add 1233 (c329 s h eq) (add 720 (c259 s h eq) (add 465 (c197 s h eq) (add 594 (c233 s h eq) (add 468 (c198 s h eq) (add 726 (c260 s h eq) (add 603 (c234 s h eq) (add 606 (c235 s h eq) (add 609 (c238 s h eq) (add 612 (c239 s h eq) (add 489 (c199 s h eq) (add 618 (c240 s h eq) (add 495 (c202 s h eq) (add 498 (c203 s h eq) (add 2037 (c406 s h eq) (add 501 (c206 s h eq) (add 630 (c241 s h eq) (add 510 (c521 s h eq) (add 462 (c519 s h eq) (add 464 (c634 s h eq) (add 474 (c419 s h eq) (add 507 (c520 s h eq) (add 0 (c0 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c658 : Cut (present s) (2^509 ||| 2^511 ||| 2^1559) (2^1582 ||| 2^1569) := propagate (add 1653 (c633 s h eq) (add 1581 (c635 s h eq) (add 1575 (c333 s h eq) (add 1578 (c335 s h eq) (add 1965 (c405 s h eq) (add 1593 (c338 s h eq) (add 1599 (c341 s h eq) (add 1602 (c344 s h eq) (add 1605 (c347 s h eq) (add 1737 (c376 s h eq) (add 1743 (c379 s h eq) (add 1746 (c382 s h eq) (add 1749 (c385 s h eq) (add 2037 (c406 s h eq) (add 1647 (c357 s h eq) (add 1650 (c359 s h eq) (add 1576 (c334 s h eq) (add 1579 (c336 s h eq) (add 2350 (c409 s h eq) (add 1594 (c339 s h eq) (add 1600 (c342 s h eq) (add 1603 (c345 s h eq) (add 1606 (c348 s h eq) (add 2374 (c410 s h eq) (add 1738 (c377 s h eq) (add 1744 (c380 s h eq) (add 1747 (c383 s h eq) (add 1750 (c386 s h eq) (add 1651 (c360 s h eq) (add 1648 (c358 s h eq) (add 1557 (c429 s h eq) (add 1558 (c501 s h eq) (add 1641 (c6 s h) (add 1642 (c505 s h eq) (add 1654 (c506 s h eq) (add 1570 (c612 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c659 : Cut (present s) (2^1577) (2^1582 ||| 2^1569) := propagate (add 1653 (c633 s h eq) (add 1581 (c635 s h eq) (add 1575 (c333 s h eq) (add 1578 (c335 s h eq) (add 1965 (c405 s h eq) (add 1593 (c338 s h eq) (add 1599 (c341 s h eq) (add 1602 (c344 s h eq) (add 1605 (c347 s h eq) (add 1737 (c376 s h eq) (add 1743 (c379 s h eq) (add 1746 (c382 s h eq) (add 1749 (c385 s h eq) (add 2037 (c406 s h eq) (add 1647 (c357 s h eq) (add 1650 (c359 s h eq) (add 1576 (c334 s h eq) (add 1579 (c336 s h eq) (add 2350 (c409 s h eq) (add 1594 (c339 s h eq) (add 1600 (c342 s h eq) (add 1603 (c345 s h eq) (add 1606 (c348 s h eq) (add 2374 (c410 s h eq) (add 1738 (c377 s h eq) (add 1744 (c380 s h eq) (add 1747 (c383 s h eq) (add 1750 (c386 s h eq) (add 1651 (c360 s h eq) (add 1648 (c358 s h eq) (add 1570 (c432 s h eq) (add 1642 (c463 s h eq) (add 1641 (c508 s h eq) (add 1557 (c6 s h) (add 1558 (c428 s h eq) (add 1654 (c485 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c660 : Cut (present s) (2^509 ||| 2^511 ||| 2^1643) (2^1582 ||| 2^1569) := propagate (add 1576 (c334 s h eq) (add 1579 (c336 s h eq) (add 2350 (c409 s h eq) (add 1594 (c339 s h eq) (add 1600 (c342 s h eq) (add 1603 (c345 s h eq) (add 1606 (c348 s h eq) (add 2374 (c410 s h eq) (add 1738 (c377 s h eq) (add 1744 (c380 s h eq) (add 1747 (c383 s h eq) (add 1750 (c386 s h eq) (add 1651 (c360 s h eq) (add 1648 (c358 s h eq) (add 1653 (c633 s h eq) (add 1581 (c635 s h eq) (add 1575 (c333 s h eq) (add 1578 (c335 s h eq) (add 1965 (c405 s h eq) (add 1593 (c338 s h eq) (add 1599 (c341 s h eq) (add 1602 (c344 s h eq) (add 1605 (c347 s h eq) (add 1737 (c376 s h eq) (add 1743 (c379 s h eq) (add 1746 (c382 s h eq) (add 1749 (c385 s h eq) (add 2037 (c406 s h eq) (add 1647 (c357 s h eq) (add 1650 (c359 s h eq) (add 1642 (c464 s h eq) (add 1654 (c487 s h eq) (add 1641 (c509 s h eq) (add 1570 (c529 s h eq) (add 1558 (c7 s h) (add 1557 (c6 s h) (add 0 (c428 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c661 : Cut (present s) (2^450 ||| 2^509 ||| 2^511) (2^1583 ||| 2^1060) := propagate (add 1664 (c363 s h eq) (add 1667 (c364 s h eq) (add 1796 (c399 s h eq) (add 1670 (c365 s h eq) (add 1673 (c366 s h eq) (add 2060 (c408 s h eq) (add 1676 (c367 s h eq) (add 1679 (c368 s h eq) (add 1685 (c369 s h eq) (add 1688 (c370 s h eq) (add 1691 (c371 s h eq) (add 1694 (c372 s h eq) (add 1697 (c373 s h eq) (add 1700 (c374 s h eq) (add 1829 (c400 s h eq) (add 1703 (c375 s h eq) (add 1832 (c401 s h eq) (add 1835 (c402 s h eq) (add 1580 (c337 s h eq) (add 1838 (c403 s h eq) (add 1841 (c404 s h eq) (add 1595 (c340 s h eq) (add 1601 (c343 s h eq) (add 1604 (c346 s h eq) (add 1607 (c349 s h eq) (add 1739 (c378 s h eq) (add 1613 (c350 s h eq) (add 2387 (c411 s h eq) (add 1616 (c351 s h eq) (add 1745 (c381 s h eq) (add 2051 (c407 s h eq) (add 1619 (c352 s h eq) (add 1748 (c384 s h eq) (add 1622 (c353 s h eq) (add 1751 (c387 s h eq) (add 2393 (c412 s h eq) (add 1625 (c354 s h eq) (add 1628 (c355 s h eq) (add 1757 (c388 s h eq) (add 1631 (c356 s h eq) (add 1760 (c389 s h eq) (add 1763 (c390 s h eq) (add 1766 (c391 s h eq) (add 1769 (c392 s h eq) (add 1655 (c636 s h eq) (add 1772 (c393 s h eq) (add 1775 (c394 s h eq) (add 1790 (c398 s h eq) (add 1652 (c361 s h eq) (add 1781 (c395 s h eq) (add 1787 (c397 s h eq) (add 1784 (c396 s h eq) (add 1661 (c362 s h eq) (add 1576 (c334 s h eq) (add 1579 (c336 s h eq) (add 2350 (c409 s h eq) (add 1594 (c339 s h eq) (add 1600 (c342 s h eq) (add 1603 (c345 s h eq) (add 1606 (c348 s h eq) (add 2374 (c410 s h eq) (add 1738 (c377 s h eq) (add 1744 (c380 s h eq) (add 1747 (c383 s h eq) (add 1750 (c386 s h eq) (add 1651 (c360 s h eq) (add 1648 (c358 s h eq) (add 1653 (c633 s h eq) (add 1581 (c635 s h eq) (add 1575 (c333 s h eq) (add 1578 (c335 s h eq) (add 1965 (c405 s h eq) (add 1593 (c338 s h eq) (add 1599 (c341 s h eq) (add 1602 (c344 s h eq) (add 1605 (c347 s h eq) (add 1737 (c376 s h eq) (add 1743 (c379 s h eq) (add 1746 (c382 s h eq) (add 1749 (c385 s h eq) (add 2037 (c406 s h eq) (add 1647 (c357 s h eq) (add 1650 (c359 s h eq) (add 891 (c530 s h eq) (add 892 (c531 s h eq) (add 893 (c532 s h eq) (add 838 (c528 s h eq) (add 827 (c527 s h eq) (add 825 (c526 s h eq) (add 1582 (c641 s h eq) (add 1569 (c653 s h eq) (add 1571 (c654 s h eq) (add 1559 (c658 s h eq) (add 1577 (c659 s h eq) (add 1643 (c660 s h eq) (add 1649 (c8 s h) (add 1570 (c435 s h eq) (add 1642 (c465 s h eq) (add 1654 (c488 s h eq) (add 1641 (c510 s h eq) (add 1558 (c7 s h) (add 1557 (c6 s h) (add 0 (c428 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c662 : Cut (present s) (2^1649) (2^1582) := propagate (add 1576 (c334 s h eq) (add 1579 (c336 s h eq) (add 2350 (c409 s h eq) (add 1594 (c339 s h eq) (add 1600 (c342 s h eq) (add 1603 (c345 s h eq) (add 1606 (c348 s h eq) (add 2374 (c410 s h eq) (add 1738 (c377 s h eq) (add 1744 (c380 s h eq) (add 1747 (c383 s h eq) (add 1750 (c386 s h eq) (add 1651 (c360 s h eq) (add 1648 (c358 s h eq) (add 1653 (c633 s h eq) (add 1581 (c635 s h eq) (add 1575 (c333 s h eq) (add 1578 (c335 s h eq) (add 1965 (c405 s h eq) (add 1593 (c338 s h eq) (add 1599 (c341 s h eq) (add 1602 (c344 s h eq) (add 1605 (c347 s h eq) (add 1737 (c376 s h eq) (add 1743 (c379 s h eq) (add 1746 (c382 s h eq) (add 1749 (c385 s h eq) (add 2037 (c406 s h eq) (add 1647 (c357 s h eq) (add 1650 (c359 s h eq) (add 1570 (c435 s h eq) (add 1642 (c465 s h eq) (add 1654 (c488 s h eq) (add 1569 (c499 s h eq) (add 1641 (c510 s h eq) (add 1558 (c7 s h) (add 1557 (c6 s h) (add 0 (c428 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c663 : Cut (present s) (2^450 ||| 2^511 ||| 2^833 ||| 2^1557) 16509204098230248707057910416627679831735766236226440534175716701510877827000240058851323550667170524945441751764496943638224851295459903371648884226211724374178452600112405903323384676168263140020424264643386958741984870060436745123382093997033718164170993745547755520 := propagate (add 1032 (c316 s h eq) (add 1035 (c319 s h eq) (add 915 (c284 s h eq) (add 801 (c262 s h eq) (add 807 (c265 s h eq) (add 936 (c291 s h eq) (add 1323 (c331 s h eq) (add 939 (c294 s h eq) (add 1233 (c329 s h eq) (add 849 (c271 s h eq) (add 852 (c274 s h eq) (add 1011 (c310 s h eq) (add 987 (c303 s h eq) (add 9 (c11 s h eq) (add 15 (c13 s h eq) (add 18 (c15 s h eq) (add 21 (c17 s h eq) (add 27 (c19 s h eq) (add 30 (c21 s h eq) (add 33 (c23 s h eq) (add 36 (c25 s h eq) (add 39 (c27 s h eq) (add 42 (c29 s h eq) (add 45 (c31 s h eq) (add 84 (c33 s h eq) (add 93 (c35 s h eq) (add 99 (c37 s h eq) (add 102 (c39 s h eq) (add 105 (c41 s h eq) (add 108 (c43 s h eq) (add 111 (c45 s h eq) (add 114 (c47 s h eq) (add 117 (c49 s h eq) (add 120 (c51 s h eq) (add 126 (c53 s h eq) (add 132 (c55 s h eq) (add 135 (c57 s h eq) (add 138 (c59 s h eq) (add 141 (c61 s h eq) (add 144 (c63 s h eq) (add 147 (c65 s h eq) (add 150 (c67 s h eq) (add 156 (c69 s h eq) (add 159 (c71 s h eq) (add 162 (c73 s h eq) (add 165 (c75 s h eq) (add 168 (c77 s h eq) (add 171 (c79 s h eq) (add 174 (c81 s h eq) (add 177 (c83 s h eq) (add 180 (c85 s h eq) (add 183 (c87 s h eq) (add 186 (c89 s h eq) (add 189 (c91 s h eq) (add 195 (c93 s h eq) (add 198 (c95 s h eq) (add 201 (c97 s h eq) (add 204 (c99 s h eq) (add 207 (c101 s h eq) (add 210 (c103 s h eq) (add 213 (c105 s h eq) (add 216 (c107 s h eq) (add 219 (c109 s h eq) (add 222 (c111 s h eq) (add 225 (c113 s h eq) (add 228 (c115 s h eq) (add 231 (c117 s h eq) (add 234 (c119 s h eq) (add 237 (c121 s h eq) (add 240 (c123 s h eq) (add 243 (c125 s h eq) (add 246 (c127 s h eq) (add 249 (c129 s h eq) (add 252 (c131 s h eq) (add 255 (c133 s h eq) (add 258 (c134 s h eq) (add 261 (c136 s h eq) (add 264 (c137 s h eq) (add 267 (c139 s h eq) (add 270 (c141 s h eq) (add 273 (c143 s h eq) (add 276 (c145 s h eq) (add 279 (c147 s h eq) (add 282 (c148 s h eq) (add 285 (c150 s h eq) (add 288 (c151 s h eq) (add 351 (c183 s h eq) (add 294 (c153 s h eq) (add 297 (c154 s h eq) (add 300 (c156 s h eq) (add 348 (c181 s h eq) (add 312 (c159 s h eq) (add 315 (c161 s h eq) (add 318 (c163 s h eq) (add 321 (c165 s h eq) (add 324 (c167 s h eq) (add 327 (c169 s h eq) (add 336 (c173 s h eq) (add 339 (c175 s h eq) (add 342 (c177 s h eq) (add 345 (c179 s h eq) (add 10 (c12 s h eq) (add 16 (c14 s h eq) (add 19 (c16 s h eq) (add 22 (c18 s h eq) (add 28 (c20 s h eq) (add 31 (c22 s h eq) (add 34 (c24 s h eq) (add 37 (c26 s h eq) (add 40 (c28 s h eq) (add 43 (c30 s h eq) (add 46 (c32 s h eq) (add 85 (c34 s h eq) (add 94 (c36 s h eq) (add 100 (c38 s h eq) (add 103 (c40 s h eq) (add 106 (c42 s h eq) (add 109 (c44 s h eq) (add 112 (c46 s h eq) (add 115 (c48 s h eq) (add 118 (c50 s h eq) (add 121 (c52 s h eq) (add 127 (c54 s h eq) (add 133 (c56 s h eq) (add 136 (c58 s h eq) (add 139 (c60 s h eq) (add 142 (c62 s h eq) (add 145 (c64 s h eq) (add 148 (c66 s h eq) (add 151 (c68 s h eq) (add 157 (c70 s h eq) (add 160 (c72 s h eq) (add 163 (c74 s h eq) (add 166 (c76 s h eq) (add 169 (c78 s h eq) (add 172 (c80 s h eq) (add 175 (c82 s h eq) (add 178 (c84 s h eq) (add 181 (c86 s h eq) (add 184 (c88 s h eq) (add 187 (c90 s h eq) (add 190 (c92 s h eq) (add 196 (c94 s h eq) (add 199 (c96 s h eq) (add 202 (c98 s h eq) (add 205 (c100 s h eq) (add 208 (c102 s h eq) (add 211 (c104 s h eq) (add 214 (c106 s h eq) (add 217 (c108 s h eq) (add 220 (c110 s h eq) (add 223 (c112 s h eq) (add 226 (c114 s h eq) (add 229 (c116 s h eq) (add 232 (c118 s h eq) (add 235 (c120 s h eq) (add 238 (c122 s h eq) (add 241 (c124 s h eq) (add 244 (c126 s h eq) (add 247 (c128 s h eq) (add 250 (c130 s h eq) (add 253 (c132 s h eq) (add 259 (c135 s h eq) (add 265 (c138 s h eq) (add 268 (c140 s h eq) (add 271 (c142 s h eq) (add 274 (c144 s h eq) (add 277 (c146 s h eq) (add 283 (c149 s h eq) (add 289 (c152 s h eq) (add 298 (c155 s h eq) (add 301 (c157 s h eq) (add 355 (c184 s h eq) (add 349 (c182 s h eq) (add 310 (c158 s h eq) (add 313 (c160 s h eq) (add 316 (c162 s h eq) (add 319 (c164 s h eq) (add 322 (c166 s h eq) (add 325 (c168 s h eq) (add 328 (c170 s h eq) (add 331 (c171 s h eq) (add 334 (c172 s h eq) (add 337 (c174 s h eq) (add 340 (c176 s h eq) (add 343 (c178 s h eq) (add 346 (c180 s h eq) (add 831 (c449 s h eq) (add 51 (c571 s h eq) (add 54 (c572 s h eq) (add 57 (c573 s h eq) (add 60 (c574 s h eq) (add 63 (c575 s h eq) (add 66 (c576 s h eq) (add 69 (c577 s h eq) (add 75 (c578 s h eq) (add 87 (c580 s h eq) (add 90 (c581 s h eq) (add 52 (c583 s h eq) (add 58 (c585 s h eq) (add 61 (c586 s h eq) (add 64 (c587 s h eq) (add 67 (c588 s h eq) (add 70 (c589 s h eq) (add 76 (c591 s h eq) (add 88 (c593 s h eq) (add 843 (c3 s h) (add 81 (c579 s h eq) (add 153 (c582 s h eq) (add 78 (c9 s h) (add 82 (c561 s h eq) (add 292 (c567 s h eq) (add 73 (c590 s h eq) (add 79 (c592 s h eq) (add 91 (c594 s h eq) (add 55 (c584 s h eq) (add 0 (c10 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c664 : Cut (present s) (2^450 ||| 2^509 ||| 2^511) (2^1641 ||| 2^1583 ||| 2^1569) := propagate (add 1653 (c633 s h eq) (add 1581 (c635 s h eq) (add 1575 (c333 s h eq) (add 1578 (c335 s h eq) (add 1965 (c405 s h eq) (add 1593 (c338 s h eq) (add 1599 (c341 s h eq) (add 1602 (c344 s h eq) (add 1605 (c347 s h eq) (add 1737 (c376 s h eq) (add 1743 (c379 s h eq) (add 1746 (c382 s h eq) (add 1749 (c385 s h eq) (add 2037 (c406 s h eq) (add 1647 (c357 s h eq) (add 1650 (c359 s h eq) (add 1664 (c363 s h eq) (add 1667 (c364 s h eq) (add 1796 (c399 s h eq) (add 1670 (c365 s h eq) (add 1673 (c366 s h eq) (add 2060 (c408 s h eq) (add 1676 (c367 s h eq) (add 1679 (c368 s h eq) (add 1685 (c369 s h eq) (add 1688 (c370 s h eq) (add 1691 (c371 s h eq) (add 1694 (c372 s h eq) (add 1697 (c373 s h eq) (add 1700 (c374 s h eq) (add 1829 (c400 s h eq) (add 1703 (c375 s h eq) (add 1832 (c401 s h eq) (add 1835 (c402 s h eq) (add 1580 (c337 s h eq) (add 1838 (c403 s h eq) (add 1841 (c404 s h eq) (add 1595 (c340 s h eq) (add 1601 (c343 s h eq) (add 1604 (c346 s h eq) (add 1607 (c349 s h eq) (add 1739 (c378 s h eq) (add 1613 (c350 s h eq) (add 1616 (c351 s h eq) (add 1745 (c381 s h eq) (add 2051 (c407 s h eq) (add 1619 (c352 s h eq) (add 1748 (c384 s h eq) (add 1622 (c353 s h eq) (add 1751 (c387 s h eq) (add 1625 (c354 s h eq) (add 1628 (c355 s h eq) (add 1757 (c388 s h eq) (add 1631 (c356 s h eq) (add 1760 (c389 s h eq) (add 1763 (c390 s h eq) (add 1766 (c391 s h eq) (add 1769 (c392 s h eq) (add 1655 (c636 s h eq) (add 1772 (c393 s h eq) (add 1775 (c394 s h eq) (add 1790 (c398 s h eq) (add 1652 (c361 s h eq) (add 1781 (c395 s h eq) (add 1787 (c397 s h eq) (add 1784 (c396 s h eq) (add 1661 (c362 s h eq) (add 1576 (c334 s h eq) (add 1579 (c336 s h eq) (add 2350 (c409 s h eq) (add 1594 (c339 s h eq) (add 1600 (c342 s h eq) (add 1603 (c345 s h eq) (add 1606 (c348 s h eq) (add 2374 (c410 s h eq) (add 1738 (c377 s h eq) (add 1744 (c380 s h eq) (add 1747 (c383 s h eq) (add 1750 (c386 s h eq) (add 1651 (c360 s h eq) (add 1648 (c358 s h eq) (add 1034 (c318 s h eq) (add 1037 (c321 s h eq) (add 917 (c286 s h eq) (add 803 (c264 s h eq) (add 809 (c267 s h eq) (add 938 (c293 s h eq) (add 941 (c296 s h eq) (add 2387 (c411 s h eq) (add 851 (c273 s h eq) (add 854 (c276 s h eq) (add 2393 (c412 s h eq) (add 1013 (c312 s h eq) (add 989 (c305 s h eq) (add 1032 (c316 s h eq) (add 1035 (c319 s h eq) (add 915 (c284 s h eq) (add 801 (c262 s h eq) (add 807 (c265 s h eq) (add 936 (c291 s h eq) (add 1323 (c331 s h eq) (add 939 (c294 s h eq) (add 1233 (c329 s h eq) (add 849 (c271 s h eq) (add 852 (c274 s h eq) (add 1011 (c310 s h eq) (add 987 (c303 s h eq) (add 9 (c11 s h eq) (add 15 (c13 s h eq) (add 18 (c15 s h eq) (add 21 (c17 s h eq) (add 27 (c19 s h eq) (add 30 (c21 s h eq) (add 33 (c23 s h eq) (add 36 (c25 s h eq) (add 39 (c27 s h eq) (add 42 (c29 s h eq) (add 45 (c31 s h eq) (add 84 (c33 s h eq) (add 93 (c35 s h eq) (add 99 (c37 s h eq) (add 102 (c39 s h eq) (add 105 (c41 s h eq) (add 108 (c43 s h eq) (add 111 (c45 s h eq) (add 114 (c47 s h eq) (add 117 (c49 s h eq) (add 120 (c51 s h eq) (add 126 (c53 s h eq) (add 132 (c55 s h eq) (add 135 (c57 s h eq) (add 138 (c59 s h eq) (add 141 (c61 s h eq) (add 144 (c63 s h eq) (add 147 (c65 s h eq) (add 150 (c67 s h eq) (add 156 (c69 s h eq) (add 159 (c71 s h eq) (add 162 (c73 s h eq) (add 165 (c75 s h eq) (add 168 (c77 s h eq) (add 171 (c79 s h eq) (add 174 (c81 s h eq) (add 177 (c83 s h eq) (add 180 (c85 s h eq) (add 183 (c87 s h eq) (add 186 (c89 s h eq) (add 189 (c91 s h eq) (add 195 (c93 s h eq) (add 198 (c95 s h eq) (add 201 (c97 s h eq) (add 204 (c99 s h eq) (add 207 (c101 s h eq) (add 210 (c103 s h eq) (add 213 (c105 s h eq) (add 216 (c107 s h eq) (add 219 (c109 s h eq) (add 222 (c111 s h eq) (add 225 (c113 s h eq) (add 228 (c115 s h eq) (add 231 (c117 s h eq) (add 234 (c119 s h eq) (add 237 (c121 s h eq) (add 240 (c123 s h eq) (add 243 (c125 s h eq) (add 246 (c127 s h eq) (add 249 (c129 s h eq) (add 252 (c131 s h eq) (add 255 (c133 s h eq) (add 258 (c134 s h eq) (add 261 (c136 s h eq) (add 264 (c137 s h eq) (add 267 (c139 s h eq) (add 270 (c141 s h eq) (add 273 (c143 s h eq) (add 276 (c145 s h eq) (add 279 (c147 s h eq) (add 282 (c148 s h eq) (add 285 (c150 s h eq) (add 288 (c151 s h eq) (add 351 (c183 s h eq) (add 294 (c153 s h eq) (add 297 (c154 s h eq) (add 300 (c156 s h eq) (add 348 (c181 s h eq) (add 312 (c159 s h eq) (add 315 (c161 s h eq) (add 318 (c163 s h eq) (add 321 (c165 s h eq) (add 324 (c167 s h eq) (add 327 (c169 s h eq) (add 336 (c173 s h eq) (add 339 (c175 s h eq) (add 342 (c177 s h eq) (add 345 (c179 s h eq) (add 10 (c12 s h eq) (add 16 (c14 s h eq) (add 19 (c16 s h eq) (add 22 (c18 s h eq) (add 28 (c20 s h eq) (add 31 (c22 s h eq) (add 34 (c24 s h eq) (add 37 (c26 s h eq) (add 40 (c28 s h eq) (add 43 (c30 s h eq) (add 46 (c32 s h eq) (add 85 (c34 s h eq) (add 94 (c36 s h eq) (add 100 (c38 s h eq) (add 103 (c40 s h eq) (add 106 (c42 s h eq) (add 109 (c44 s h eq) (add 112 (c46 s h eq) (add 115 (c48 s h eq) (add 118 (c50 s h eq) (add 121 (c52 s h eq) (add 127 (c54 s h eq) (add 133 (c56 s h eq) (add 136 (c58 s h eq) (add 139 (c60 s h eq) (add 142 (c62 s h eq) (add 145 (c64 s h eq) (add 148 (c66 s h eq) (add 151 (c68 s h eq) (add 157 (c70 s h eq) (add 160 (c72 s h eq) (add 163 (c74 s h eq) (add 166 (c76 s h eq) (add 169 (c78 s h eq) (add 172 (c80 s h eq) (add 175 (c82 s h eq) (add 178 (c84 s h eq) (add 181 (c86 s h eq) (add 184 (c88 s h eq) (add 187 (c90 s h eq) (add 190 (c92 s h eq) (add 196 (c94 s h eq) (add 199 (c96 s h eq) (add 202 (c98 s h eq) (add 205 (c100 s h eq) (add 208 (c102 s h eq) (add 211 (c104 s h eq) (add 214 (c106 s h eq) (add 217 (c108 s h eq) (add 220 (c110 s h eq) (add 223 (c112 s h eq) (add 226 (c114 s h eq) (add 229 (c116 s h eq) (add 232 (c118 s h eq) (add 235 (c120 s h eq) (add 238 (c122 s h eq) (add 241 (c124 s h eq) (add 244 (c126 s h eq) (add 247 (c128 s h eq) (add 250 (c130 s h eq) (add 253 (c132 s h eq) (add 259 (c135 s h eq) (add 265 (c138 s h eq) (add 268 (c140 s h eq) (add 271 (c142 s h eq) (add 274 (c144 s h eq) (add 277 (c146 s h eq) (add 283 (c149 s h eq) (add 289 (c152 s h eq) (add 298 (c155 s h eq) (add 301 (c157 s h eq) (add 355 (c184 s h eq) (add 349 (c182 s h eq) (add 310 (c158 s h eq) (add 313 (c160 s h eq) (add 316 (c162 s h eq) (add 319 (c164 s h eq) (add 322 (c166 s h eq) (add 325 (c168 s h eq) (add 328 (c170 s h eq) (add 331 (c171 s h eq) (add 334 (c172 s h eq) (add 337 (c174 s h eq) (add 340 (c176 s h eq) (add 343 (c178 s h eq) (add 346 (c180 s h eq) (add 1060 (c661 s h eq) (add 1582 (c446 s h eq) (add 1649 (c662 s h eq) (add 307 (c570 s h eq) (add 304 (c569 s h eq) (add 295 (c568 s h eq) (add 303 (c550 s h eq) (add 291 (c549 s h eq) (add 846 (c483 s h eq) (add 848 (c475 s h eq) (add 891 (c530 s h eq) (add 124 (c564 s h eq) (add 123 (c546 s h eq) (add 893 (c532 s h eq) (add 827 (c527 s h eq) (add 825 (c526 s h eq) (add 1559 (c658 s h eq) (add 1577 (c659 s h eq) (add 1643 (c660 s h eq) (add 1557 (c6 s h) (add 1571 (c8 s h) (add 1558 (c428 s h eq) (add 1570 (c431 s h eq) (add 855 (c490 s h eq) (add 129 (c596 s h eq) (add 130 (c597 s h eq) (add 857 (c599 s h eq) (add 1642 (c533 s h eq) (add 1654 (c7 s h) (add 154 (c598 s h eq) (add 72 (c595 s h eq) (add 833 (c663 s h eq) (add 845 (c5 s h) (add 843 (c460 s h eq) (add 75 (c542 s h eq) (add 81 (c543 s h eq) (add 87 (c544 s h eq) (add 76 (c559 s h eq) (add 88 (c562 s h eq) (add 831 (c3 s h) (add 51 (c534 s h eq) (add 54 (c535 s h eq) (add 57 (c536 s h eq) (add 60 (c537 s h eq) (add 63 (c538 s h eq) (add 66 (c539 s h eq) (add 69 (c540 s h eq) (add 90 (c545 s h eq) (add 52 (c551 s h eq) (add 58 (c553 s h eq) (add 61 (c554 s h eq) (add 64 (c555 s h eq) (add 67 (c556 s h eq) (add 70 (c557 s h eq) (add 153 (c548 s h eq) (add 78 (c9 s h) (add 82 (c561 s h eq) (add 292 (c567 s h eq) (add 73 (c558 s h eq) (add 79 (c560 s h eq) (add 91 (c563 s h eq) (add 55 (c552 s h eq) (add 0 (c10 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c665 : Cut (present s) (2^450 ||| 2^845 ||| 2^1060 ||| 2^1559) 16509204098229779487256110122863306634379796907672608549201119857539835458288317394378659848685423811808030481053193909012025807204046204453482240336007864282871787606039903420081025640394185984652419316431143511892413143283989331632574228854206626396683563957433139200 := propagate (add 1032 (c316 s h eq) (add 1035 (c319 s h eq) (add 915 (c284 s h eq) (add 801 (c262 s h eq) (add 807 (c265 s h eq) (add 936 (c291 s h eq) (add 1323 (c331 s h eq) (add 939 (c294 s h eq) (add 1233 (c329 s h eq) (add 849 (c271 s h eq) (add 852 (c274 s h eq) (add 1011 (c310 s h eq) (add 987 (c303 s h eq) (add 9 (c11 s h eq) (add 15 (c13 s h eq) (add 18 (c15 s h eq) (add 21 (c17 s h eq) (add 27 (c19 s h eq) (add 30 (c21 s h eq) (add 33 (c23 s h eq) (add 36 (c25 s h eq) (add 39 (c27 s h eq) (add 42 (c29 s h eq) (add 45 (c31 s h eq) (add 84 (c33 s h eq) (add 93 (c35 s h eq) (add 99 (c37 s h eq) (add 102 (c39 s h eq) (add 105 (c41 s h eq) (add 108 (c43 s h eq) (add 111 (c45 s h eq) (add 114 (c47 s h eq) (add 117 (c49 s h eq) (add 120 (c51 s h eq) (add 126 (c53 s h eq) (add 132 (c55 s h eq) (add 135 (c57 s h eq) (add 138 (c59 s h eq) (add 141 (c61 s h eq) (add 144 (c63 s h eq) (add 147 (c65 s h eq) (add 150 (c67 s h eq) (add 156 (c69 s h eq) (add 159 (c71 s h eq) (add 162 (c73 s h eq) (add 165 (c75 s h eq) (add 168 (c77 s h eq) (add 171 (c79 s h eq) (add 174 (c81 s h eq) (add 177 (c83 s h eq) (add 180 (c85 s h eq) (add 183 (c87 s h eq) (add 186 (c89 s h eq) (add 189 (c91 s h eq) (add 195 (c93 s h eq) (add 198 (c95 s h eq) (add 201 (c97 s h eq) (add 204 (c99 s h eq) (add 207 (c101 s h eq) (add 210 (c103 s h eq) (add 213 (c105 s h eq) (add 216 (c107 s h eq) (add 219 (c109 s h eq) (add 222 (c111 s h eq) (add 225 (c113 s h eq) (add 228 (c115 s h eq) (add 231 (c117 s h eq) (add 234 (c119 s h eq) (add 237 (c121 s h eq) (add 240 (c123 s h eq) (add 243 (c125 s h eq) (add 246 (c127 s h eq) (add 249 (c129 s h eq) (add 252 (c131 s h eq) (add 255 (c133 s h eq) (add 258 (c134 s h eq) (add 261 (c136 s h eq) (add 264 (c137 s h eq) (add 267 (c139 s h eq) (add 270 (c141 s h eq) (add 273 (c143 s h eq) (add 276 (c145 s h eq) (add 279 (c147 s h eq) (add 282 (c148 s h eq) (add 285 (c150 s h eq) (add 288 (c151 s h eq) (add 351 (c183 s h eq) (add 294 (c153 s h eq) (add 297 (c154 s h eq) (add 300 (c156 s h eq) (add 348 (c181 s h eq) (add 312 (c159 s h eq) (add 315 (c161 s h eq) (add 318 (c163 s h eq) (add 321 (c165 s h eq) (add 324 (c167 s h eq) (add 327 (c169 s h eq) (add 336 (c173 s h eq) (add 339 (c175 s h eq) (add 342 (c177 s h eq) (add 345 (c179 s h eq) (add 10 (c12 s h eq) (add 16 (c14 s h eq) (add 19 (c16 s h eq) (add 22 (c18 s h eq) (add 28 (c20 s h eq) (add 31 (c22 s h eq) (add 34 (c24 s h eq) (add 37 (c26 s h eq) (add 40 (c28 s h eq) (add 43 (c30 s h eq) (add 46 (c32 s h eq) (add 85 (c34 s h eq) (add 94 (c36 s h eq) (add 100 (c38 s h eq) (add 103 (c40 s h eq) (add 106 (c42 s h eq) (add 109 (c44 s h eq) (add 112 (c46 s h eq) (add 115 (c48 s h eq) (add 118 (c50 s h eq) (add 121 (c52 s h eq) (add 127 (c54 s h eq) (add 133 (c56 s h eq) (add 136 (c58 s h eq) (add 139 (c60 s h eq) (add 142 (c62 s h eq) (add 145 (c64 s h eq) (add 148 (c66 s h eq) (add 151 (c68 s h eq) (add 157 (c70 s h eq) (add 160 (c72 s h eq) (add 163 (c74 s h eq) (add 166 (c76 s h eq) (add 169 (c78 s h eq) (add 172 (c80 s h eq) (add 175 (c82 s h eq) (add 178 (c84 s h eq) (add 181 (c86 s h eq) (add 184 (c88 s h eq) (add 187 (c90 s h eq) (add 190 (c92 s h eq) (add 196 (c94 s h eq) (add 199 (c96 s h eq) (add 202 (c98 s h eq) (add 205 (c100 s h eq) (add 208 (c102 s h eq) (add 211 (c104 s h eq) (add 214 (c106 s h eq) (add 217 (c108 s h eq) (add 220 (c110 s h eq) (add 223 (c112 s h eq) (add 226 (c114 s h eq) (add 229 (c116 s h eq) (add 232 (c118 s h eq) (add 235 (c120 s h eq) (add 238 (c122 s h eq) (add 241 (c124 s h eq) (add 244 (c126 s h eq) (add 247 (c128 s h eq) (add 250 (c130 s h eq) (add 253 (c132 s h eq) (add 259 (c135 s h eq) (add 265 (c138 s h eq) (add 268 (c140 s h eq) (add 271 (c142 s h eq) (add 274 (c144 s h eq) (add 277 (c146 s h eq) (add 283 (c149 s h eq) (add 289 (c152 s h eq) (add 298 (c155 s h eq) (add 301 (c157 s h eq) (add 355 (c184 s h eq) (add 349 (c182 s h eq) (add 310 (c158 s h eq) (add 313 (c160 s h eq) (add 316 (c162 s h eq) (add 319 (c164 s h eq) (add 322 (c166 s h eq) (add 325 (c168 s h eq) (add 328 (c170 s h eq) (add 331 (c171 s h eq) (add 334 (c172 s h eq) (add 337 (c174 s h eq) (add 340 (c176 s h eq) (add 343 (c178 s h eq) (add 346 (c180 s h eq) (add 307 (c570 s h eq) (add 304 (c569 s h eq) (add 295 (c568 s h eq) (add 303 (c550 s h eq) (add 291 (c549 s h eq) (add 846 (c483 s h eq) (add 843 (c460 s h eq) (add 75 (c542 s h eq) (add 81 (c543 s h eq) (add 87 (c544 s h eq) (add 76 (c559 s h eq) (add 88 (c562 s h eq) (add 831 (c3 s h) (add 51 (c534 s h eq) (add 57 (c536 s h eq) (add 60 (c537 s h eq) (add 63 (c538 s h eq) (add 66 (c539 s h eq) (add 90 (c545 s h eq) (add 52 (c551 s h eq) (add 58 (c553 s h eq) (add 61 (c554 s h eq) (add 64 (c555 s h eq) (add 67 (c556 s h eq) (add 78 (c9 s h) (add 82 (c561 s h eq) (add 292 (c567 s h eq) (add 73 (c558 s h eq) (add 79 (c560 s h eq) (add 91 (c563 s h eq) (add 55 (c607 s h eq) (add 0 (c10 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c666 : Cut (present s) (2^450 ||| 2^509 ||| 2^511 ||| 2^1569) (2^1583) := propagate (add 1664 (c363 s h eq) (add 1667 (c364 s h eq) (add 1796 (c399 s h eq) (add 1670 (c365 s h eq) (add 1673 (c366 s h eq) (add 2060 (c408 s h eq) (add 1676 (c367 s h eq) (add 1679 (c368 s h eq) (add 1685 (c369 s h eq) (add 1688 (c370 s h eq) (add 1691 (c371 s h eq) (add 1694 (c372 s h eq) (add 1697 (c373 s h eq) (add 1700 (c374 s h eq) (add 1829 (c400 s h eq) (add 1703 (c375 s h eq) (add 1832 (c401 s h eq) (add 1835 (c402 s h eq) (add 1580 (c337 s h eq) (add 1838 (c403 s h eq) (add 1841 (c404 s h eq) (add 1595 (c340 s h eq) (add 1601 (c343 s h eq) (add 1604 (c346 s h eq) (add 1607 (c349 s h eq) (add 1739 (c378 s h eq) (add 1613 (c350 s h eq) (add 1616 (c351 s h eq) (add 1745 (c381 s h eq) (add 2051 (c407 s h eq) (add 1619 (c352 s h eq) (add 1748 (c384 s h eq) (add 1622 (c353 s h eq) (add 1751 (c387 s h eq) (add 1625 (c354 s h eq) (add 1628 (c355 s h eq) (add 1757 (c388 s h eq) (add 1631 (c356 s h eq) (add 1760 (c389 s h eq) (add 1763 (c390 s h eq) (add 1766 (c391 s h eq) (add 1769 (c392 s h eq) (add 1655 (c636 s h eq) (add 1772 (c393 s h eq) (add 1775 (c394 s h eq) (add 1790 (c398 s h eq) (add 1652 (c361 s h eq) (add 1781 (c395 s h eq) (add 1787 (c397 s h eq) (add 1784 (c396 s h eq) (add 1661 (c362 s h eq) (add 1576 (c334 s h eq) (add 1579 (c336 s h eq) (add 2350 (c409 s h eq) (add 1594 (c339 s h eq) (add 1600 (c342 s h eq) (add 1603 (c345 s h eq) (add 1606 (c348 s h eq) (add 2374 (c410 s h eq) (add 1738 (c377 s h eq) (add 1744 (c380 s h eq) (add 1747 (c383 s h eq) (add 1750 (c386 s h eq) (add 1651 (c360 s h eq) (add 1648 (c358 s h eq) (add 1034 (c318 s h eq) (add 1037 (c321 s h eq) (add 917 (c286 s h eq) (add 803 (c264 s h eq) (add 809 (c267 s h eq) (add 938 (c293 s h eq) (add 941 (c296 s h eq) (add 2387 (c411 s h eq) (add 851 (c273 s h eq) (add 854 (c276 s h eq) (add 2393 (c412 s h eq) (add 1013 (c312 s h eq) (add 989 (c305 s h eq) (add 1032 (c316 s h eq) (add 1035 (c319 s h eq) (add 915 (c284 s h eq) (add 801 (c262 s h eq) (add 807 (c265 s h eq) (add 936 (c291 s h eq) (add 1323 (c331 s h eq) (add 939 (c294 s h eq) (add 1233 (c329 s h eq) (add 849 (c271 s h eq) (add 852 (c274 s h eq) (add 1011 (c310 s h eq) (add 987 (c303 s h eq) (add 9 (c11 s h eq) (add 15 (c13 s h eq) (add 18 (c15 s h eq) (add 21 (c17 s h eq) (add 27 (c19 s h eq) (add 30 (c21 s h eq) (add 33 (c23 s h eq) (add 36 (c25 s h eq) (add 39 (c27 s h eq) (add 42 (c29 s h eq) (add 45 (c31 s h eq) (add 84 (c33 s h eq) (add 93 (c35 s h eq) (add 99 (c37 s h eq) (add 102 (c39 s h eq) (add 105 (c41 s h eq) (add 108 (c43 s h eq) (add 111 (c45 s h eq) (add 114 (c47 s h eq) (add 117 (c49 s h eq) (add 120 (c51 s h eq) (add 126 (c53 s h eq) (add 132 (c55 s h eq) (add 135 (c57 s h eq) (add 138 (c59 s h eq) (add 141 (c61 s h eq) (add 144 (c63 s h eq) (add 147 (c65 s h eq) (add 150 (c67 s h eq) (add 156 (c69 s h eq) (add 159 (c71 s h eq) (add 162 (c73 s h eq) (add 165 (c75 s h eq) (add 168 (c77 s h eq) (add 171 (c79 s h eq) (add 174 (c81 s h eq) (add 177 (c83 s h eq) (add 180 (c85 s h eq) (add 183 (c87 s h eq) (add 186 (c89 s h eq) (add 189 (c91 s h eq) (add 195 (c93 s h eq) (add 198 (c95 s h eq) (add 201 (c97 s h eq) (add 204 (c99 s h eq) (add 207 (c101 s h eq) (add 210 (c103 s h eq) (add 213 (c105 s h eq) (add 216 (c107 s h eq) (add 219 (c109 s h eq) (add 222 (c111 s h eq) (add 225 (c113 s h eq) (add 228 (c115 s h eq) (add 231 (c117 s h eq) (add 234 (c119 s h eq) (add 237 (c121 s h eq) (add 240 (c123 s h eq) (add 243 (c125 s h eq) (add 246 (c127 s h eq) (add 249 (c129 s h eq) (add 252 (c131 s h eq) (add 255 (c133 s h eq) (add 258 (c134 s h eq) (add 261 (c136 s h eq) (add 264 (c137 s h eq) (add 267 (c139 s h eq) (add 270 (c141 s h eq) (add 273 (c143 s h eq) (add 276 (c145 s h eq) (add 279 (c147 s h eq) (add 282 (c148 s h eq) (add 285 (c150 s h eq) (add 288 (c151 s h eq) (add 351 (c183 s h eq) (add 294 (c153 s h eq) (add 297 (c154 s h eq) (add 300 (c156 s h eq) (add 348 (c181 s h eq) (add 312 (c159 s h eq) (add 315 (c161 s h eq) (add 318 (c163 s h eq) (add 321 (c165 s h eq) (add 324 (c167 s h eq) (add 327 (c169 s h eq) (add 336 (c173 s h eq) (add 339 (c175 s h eq) (add 342 (c177 s h eq) (add 345 (c179 s h eq) (add 10 (c12 s h eq) (add 16 (c14 s h eq) (add 19 (c16 s h eq) (add 22 (c18 s h eq) (add 28 (c20 s h eq) (add 31 (c22 s h eq) (add 34 (c24 s h eq) (add 37 (c26 s h eq) (add 40 (c28 s h eq) (add 43 (c30 s h eq) (add 46 (c32 s h eq) (add 85 (c34 s h eq) (add 94 (c36 s h eq) (add 100 (c38 s h eq) (add 103 (c40 s h eq) (add 106 (c42 s h eq) (add 109 (c44 s h eq) (add 112 (c46 s h eq) (add 115 (c48 s h eq) (add 118 (c50 s h eq) (add 121 (c52 s h eq) (add 127 (c54 s h eq) (add 133 (c56 s h eq) (add 136 (c58 s h eq) (add 139 (c60 s h eq) (add 142 (c62 s h eq) (add 145 (c64 s h eq) (add 148 (c66 s h eq) (add 151 (c68 s h eq) (add 157 (c70 s h eq) (add 160 (c72 s h eq) (add 163 (c74 s h eq) (add 166 (c76 s h eq) (add 169 (c78 s h eq) (add 172 (c80 s h eq) (add 175 (c82 s h eq) (add 178 (c84 s h eq) (add 181 (c86 s h eq) (add 184 (c88 s h eq) (add 187 (c90 s h eq) (add 190 (c92 s h eq) (add 196 (c94 s h eq) (add 199 (c96 s h eq) (add 202 (c98 s h eq) (add 205 (c100 s h eq) (add 208 (c102 s h eq) (add 211 (c104 s h eq) (add 214 (c106 s h eq) (add 217 (c108 s h eq) (add 220 (c110 s h eq) (add 223 (c112 s h eq) (add 226 (c114 s h eq) (add 229 (c116 s h eq) (add 232 (c118 s h eq) (add 235 (c120 s h eq) (add 238 (c122 s h eq) (add 241 (c124 s h eq) (add 244 (c126 s h eq) (add 247 (c128 s h eq) (add 250 (c130 s h eq) (add 253 (c132 s h eq) (add 259 (c135 s h eq) (add 265 (c138 s h eq) (add 268 (c140 s h eq) (add 271 (c142 s h eq) (add 274 (c144 s h eq) (add 277 (c146 s h eq) (add 283 (c149 s h eq) (add 289 (c152 s h eq) (add 298 (c155 s h eq) (add 301 (c157 s h eq) (add 355 (c184 s h eq) (add 349 (c182 s h eq) (add 310 (c158 s h eq) (add 313 (c160 s h eq) (add 316 (c162 s h eq) (add 319 (c164 s h eq) (add 322 (c166 s h eq) (add 325 (c168 s h eq) (add 328 (c170 s h eq) (add 331 (c171 s h eq) (add 334 (c172 s h eq) (add 337 (c174 s h eq) (add 340 (c176 s h eq) (add 343 (c178 s h eq) (add 346 (c180 s h eq) (add 1060 (c661 s h eq) (add 1582 (c446 s h eq) (add 1649 (c662 s h eq) (add 307 (c570 s h eq) (add 304 (c569 s h eq) (add 295 (c568 s h eq) (add 303 (c550 s h eq) (add 291 (c549 s h eq) (add 846 (c483 s h eq) (add 848 (c475 s h eq) (add 891 (c530 s h eq) (add 124 (c564 s h eq) (add 123 (c546 s h eq) (add 893 (c532 s h eq) (add 827 (c527 s h eq) (add 825 (c526 s h eq) (add 1570 (c494 s h eq) (add 1571 (c496 s h eq) (add 1577 (c497 s h eq) (add 855 (c502 s h eq) (add 1642 (c600 s h eq) (add 1643 (c601 s h eq) (add 54 (c602 s h eq) (add 69 (c603 s h eq) (add 129 (c605 s h eq) (add 153 (c606 s h eq) (add 70 (c608 s h eq) (add 130 (c609 s h eq) (add 857 (c611 s h eq) (add 1559 (c8 s h) (add 1558 (c501 s h eq) (add 1654 (c7 s h) (add 154 (c598 s h eq) (add 72 (c604 s h eq) (add 845 (c665 s h eq) (add 833 (c5 s h) (add 831 (c449 s h eq) (add 51 (c571 s h eq) (add 57 (c573 s h eq) (add 60 (c574 s h eq) (add 63 (c575 s h eq) (add 66 (c576 s h eq) (add 75 (c578 s h eq) (add 87 (c580 s h eq) (add 90 (c581 s h eq) (add 52 (c583 s h eq) (add 58 (c585 s h eq) (add 61 (c586 s h eq) (add 64 (c587 s h eq) (add 67 (c588 s h eq) (add 76 (c591 s h eq) (add 88 (c593 s h eq) (add 843 (c3 s h) (add 81 (c579 s h eq) (add 78 (c9 s h) (add 82 (c561 s h eq) (add 292 (c567 s h eq) (add 73 (c590 s h eq) (add 79 (c592 s h eq) (add 91 (c594 s h eq) (add 55 (c610 s h eq) (add 0 (c10 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c667 : Cut (present s) (2^450 ||| 2^509 ||| 2^511) (2^1583) := propagate (add 1661 (c362 s h eq) (add 1784 (c396 s h eq) (add 1787 (c397 s h eq) (add 1781 (c395 s h eq) (add 1652 (c361 s h eq) (add 1790 (c398 s h eq) (add 1775 (c394 s h eq) (add 1772 (c393 s h eq) (add 1655 (c636 s h eq) (add 1769 (c392 s h eq) (add 1766 (c391 s h eq) (add 1763 (c390 s h eq) (add 1760 (c389 s h eq) (add 1631 (c356 s h eq) (add 1757 (c388 s h eq) (add 1628 (c355 s h eq) (add 1625 (c354 s h eq) (add 2393 (c412 s h eq) (add 1751 (c387 s h eq) (add 1622 (c353 s h eq) (add 1748 (c384 s h eq) (add 1619 (c352 s h eq) (add 2051 (c407 s h eq) (add 1745 (c381 s h eq) (add 1616 (c351 s h eq) (add 2387 (c411 s h eq) (add 1613 (c350 s h eq) (add 1739 (c378 s h eq) (add 1607 (c349 s h eq) (add 1604 (c346 s h eq) (add 1601 (c343 s h eq) (add 1595 (c340 s h eq) (add 1841 (c404 s h eq) (add 1838 (c403 s h eq) (add 1580 (c337 s h eq) (add 1835 (c402 s h eq) (add 1832 (c401 s h eq) (add 1703 (c375 s h eq) (add 1829 (c400 s h eq) (add 1700 (c374 s h eq) (add 1697 (c373 s h eq) (add 1694 (c372 s h eq) (add 1691 (c371 s h eq) (add 1688 (c370 s h eq) (add 1685 (c369 s h eq) (add 1679 (c368 s h eq) (add 1676 (c367 s h eq) (add 2060 (c408 s h eq) (add 1673 (c366 s h eq) (add 1670 (c365 s h eq) (add 1796 (c399 s h eq) (add 1667 (c364 s h eq) (add 1664 (c363 s h eq) (add 1060 (c661 s h eq) (add 1582 (c446 s h eq) (add 1649 (c662 s h eq) (add 1569 (c666 s h eq) (add 1559 (c658 s h eq) (add 1577 (c659 s h eq) (add 1643 (c660 s h eq) (add 1641 (c664 s h eq) (add 1571 (c8 s h) (add 0 (c613 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c668 : Cut (present s) 0 (2^1583 ||| 2^515 ||| 2^514 ||| 2^513) := propagate (add 517 (c208 s h eq) (add 523 (c212 s h eq) (add 535 (c217 s h eq) (add 418 (c187 s h eq) (add 679 (c246 s h eq) (add 553 (c223 s h eq) (add 427 (c191 s h eq) (add 1327 (c332 s h eq) (add 559 (c227 s h eq) (add 1282 (c330 s h eq) (add 697 (c251 s h eq) (add 703 (c255 s h eq) (add 463 (c196 s h eq) (add 607 (c236 s h eq) (add 490 (c200 s h eq) (add 499 (c204 s h eq) (add 518 (c209 s h eq) (add 2060 (c408 s h eq) (add 524 (c213 s h eq) (add 536 (c218 s h eq) (add 419 (c188 s h eq) (add 680 (c247 s h eq) (add 554 (c224 s h eq) (add 428 (c192 s h eq) (add 560 (c228 s h eq) (add 698 (c252 s h eq) (add 704 (c256 s h eq) (add 2051 (c407 s h eq) (add 608 (c237 s h eq) (add 500 (c205 s h eq) (add 491 (c201 s h eq) (add 512 (c655 s h eq) (add 508 (c656 s h eq) (add 511 (c1 s h) (add 450 (c657 s h eq) (add 464 (c418 s h eq) (add 509 (c2 s h) (add 0 (c667 s h eq) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c669 : Cut (present s) 0 (2^1583 ||| 2^515 ||| 2^514) := propagate (add 491 (c201 s h eq) (add 500 (c205 s h eq) (add 608 (c237 s h eq) (add 2051 (c407 s h eq) (add 704 (c256 s h eq) (add 698 (c252 s h eq) (add 560 (c228 s h eq) (add 428 (c192 s h eq) (add 554 (c224 s h eq) (add 680 (c247 s h eq) (add 419 (c188 s h eq) (add 536 (c218 s h eq) (add 524 (c213 s h eq) (add 2060 (c408 s h eq) (add 518 (c209 s h eq) (add 499 (c204 s h eq) (add 490 (c200 s h eq) (add 607 (c236 s h eq) (add 463 (c196 s h eq) (add 703 (c255 s h eq) (add 697 (c251 s h eq) (add 1282 (c330 s h eq) (add 559 (c227 s h eq) (add 1327 (c332 s h eq) (add 427 (c191 s h eq) (add 553 (c223 s h eq) (add 679 (c246 s h eq) (add 418 (c187 s h eq) (add 535 (c217 s h eq) (add 523 (c212 s h eq) (add 517 (c208 s h eq) (add 513 (c668 s h eq) (add 508 (c422 s h eq) (add 509 (c525 s h eq) (add 511 (c1 s h) (add 512 (c518 s h eq) (add 464 (c522 s h eq) (add 0 (c2 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c670 : Cut (present s) (2^511) (2^515 ||| 2^513 ||| 2^509) := propagate (add 518 (c209 s h eq) (add 2060 (c408 s h eq) (add 524 (c213 s h eq) (add 536 (c218 s h eq) (add 419 (c188 s h eq) (add 680 (c247 s h eq) (add 554 (c224 s h eq) (add 428 (c192 s h eq) (add 560 (c228 s h eq) (add 698 (c252 s h eq) (add 704 (c256 s h eq) (add 2051 (c407 s h eq) (add 608 (c237 s h eq) (add 500 (c205 s h eq) (add 491 (c201 s h eq) (add 512 (c518 s h eq) (add 450 (c657 s h eq) (add 464 (c2 s h) (add 0 (c418 s h eq) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c671 : Cut (present s) (2^514 ||| 2^1559) 0 := propagate (add 1653 (c633 s h eq) (add 1581 (c635 s h eq) (add 1575 (c333 s h eq) (add 1578 (c335 s h eq) (add 1965 (c405 s h eq) (add 1593 (c338 s h eq) (add 1599 (c341 s h eq) (add 1602 (c344 s h eq) (add 1605 (c347 s h eq) (add 1737 (c376 s h eq) (add 1743 (c379 s h eq) (add 1746 (c382 s h eq) (add 1749 (c385 s h eq) (add 2037 (c406 s h eq) (add 1647 (c357 s h eq) (add 1650 (c359 s h eq) (add 1576 (c334 s h eq) (add 1579 (c336 s h eq) (add 2350 (c409 s h eq) (add 1594 (c339 s h eq) (add 1600 (c342 s h eq) (add 1603 (c345 s h eq) (add 1606 (c348 s h eq) (add 2374 (c410 s h eq) (add 1738 (c377 s h eq) (add 1744 (c380 s h eq) (add 1747 (c383 s h eq) (add 1750 (c386 s h eq) (add 1651 (c360 s h eq) (add 1648 (c358 s h eq) (add 1582 (c630 s h eq) (add 1570 (c629 s h eq) (add 1569 (c627 s h eq) (add 1557 (c429 s h eq) (add 1558 (c501 s h eq) (add 1641 (c6 s h) (add 1642 (c505 s h eq) (add 1654 (c506 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c672 : Cut (present s) (2^514) (2^1583) := propagate (add 1664 (c363 s h eq) (add 1667 (c364 s h eq) (add 1796 (c399 s h eq) (add 1670 (c365 s h eq) (add 1673 (c366 s h eq) (add 2060 (c408 s h eq) (add 1676 (c367 s h eq) (add 1679 (c368 s h eq) (add 1685 (c369 s h eq) (add 1688 (c370 s h eq) (add 1691 (c371 s h eq) (add 1694 (c372 s h eq) (add 1697 (c373 s h eq) (add 1700 (c374 s h eq) (add 1829 (c400 s h eq) (add 1703 (c375 s h eq) (add 1832 (c401 s h eq) (add 1835 (c402 s h eq) (add 1580 (c337 s h eq) (add 1838 (c403 s h eq) (add 1841 (c404 s h eq) (add 1595 (c340 s h eq) (add 1601 (c343 s h eq) (add 1604 (c346 s h eq) (add 1607 (c349 s h eq) (add 1739 (c378 s h eq) (add 1613 (c350 s h eq) (add 2387 (c411 s h eq) (add 1616 (c351 s h eq) (add 1745 (c381 s h eq) (add 2051 (c407 s h eq) (add 1619 (c352 s h eq) (add 1748 (c384 s h eq) (add 1622 (c353 s h eq) (add 1751 (c387 s h eq) (add 2393 (c412 s h eq) (add 1625 (c354 s h eq) (add 1628 (c355 s h eq) (add 1757 (c388 s h eq) (add 1631 (c356 s h eq) (add 1760 (c389 s h eq) (add 1763 (c390 s h eq) (add 1766 (c391 s h eq) (add 1769 (c392 s h eq) (add 1655 (c636 s h eq) (add 1772 (c393 s h eq) (add 1775 (c394 s h eq) (add 1790 (c398 s h eq) (add 1652 (c361 s h eq) (add 1781 (c395 s h eq) (add 1787 (c397 s h eq) (add 1784 (c396 s h eq) (add 1661 (c362 s h eq) (add 1576 (c334 s h eq) (add 1579 (c336 s h eq) (add 2350 (c409 s h eq) (add 1594 (c339 s h eq) (add 1600 (c342 s h eq) (add 1603 (c345 s h eq) (add 1606 (c348 s h eq) (add 2374 (c410 s h eq) (add 1738 (c377 s h eq) (add 1744 (c380 s h eq) (add 1747 (c383 s h eq) (add 1750 (c386 s h eq) (add 1651 (c360 s h eq) (add 1648 (c358 s h eq) (add 1653 (c633 s h eq) (add 1581 (c635 s h eq) (add 1575 (c333 s h eq) (add 1578 (c335 s h eq) (add 1965 (c405 s h eq) (add 1593 (c338 s h eq) (add 1599 (c341 s h eq) (add 1602 (c344 s h eq) (add 1605 (c347 s h eq) (add 1737 (c376 s h eq) (add 1743 (c379 s h eq) (add 1746 (c382 s h eq) (add 1749 (c385 s h eq) (add 2037 (c406 s h eq) (add 1647 (c357 s h eq) (add 1650 (c359 s h eq) (add 1569 (c627 s h eq) (add 1570 (c629 s h eq) (add 1582 (c630 s h eq) (add 1571 (c631 s h eq) (add 1577 (c659 s h eq) (add 1649 (c662 s h eq) (add 1559 (c671 s h eq) (add 1643 (c8 s h) (add 1642 (c464 s h eq) (add 1654 (c487 s h eq) (add 1641 (c509 s h eq) (add 1558 (c7 s h) (add 1557 (c6 s h) (add 0 (c428 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c673 : Cut (present s) (2^515 ||| 2^1643) 0 := propagate (add 1576 (c334 s h eq) (add 1579 (c336 s h eq) (add 2350 (c409 s h eq) (add 1594 (c339 s h eq) (add 1600 (c342 s h eq) (add 1603 (c345 s h eq) (add 1606 (c348 s h eq) (add 2374 (c410 s h eq) (add 1738 (c377 s h eq) (add 1744 (c380 s h eq) (add 1747 (c383 s h eq) (add 1750 (c386 s h eq) (add 1651 (c360 s h eq) (add 1648 (c358 s h eq) (add 1653 (c633 s h eq) (add 1581 (c635 s h eq) (add 1575 (c333 s h eq) (add 1578 (c335 s h eq) (add 1965 (c405 s h eq) (add 1593 (c338 s h eq) (add 1599 (c341 s h eq) (add 1602 (c344 s h eq) (add 1605 (c347 s h eq) (add 1737 (c376 s h eq) (add 1743 (c379 s h eq) (add 1746 (c382 s h eq) (add 1749 (c385 s h eq) (add 2037 (c406 s h eq) (add 1647 (c357 s h eq) (add 1650 (c359 s h eq) (add 1582 (c623 s h eq) (add 1570 (c622 s h eq) (add 1569 (c620 s h eq) (add 1642 (c464 s h eq) (add 1654 (c487 s h eq) (add 1641 (c509 s h eq) (add 1558 (c7 s h) (add 1557 (c6 s h) (add 0 (c428 s h eq) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c674 : Cut (present s) 0 (2^1583 ||| 2^514) := propagate (add 1648 (c358 s h eq) (add 1651 (c360 s h eq) (add 1750 (c386 s h eq) (add 1747 (c383 s h eq) (add 1744 (c380 s h eq) (add 1738 (c377 s h eq) (add 2374 (c410 s h eq) (add 1606 (c348 s h eq) (add 1603 (c345 s h eq) (add 1600 (c342 s h eq) (add 1594 (c339 s h eq) (add 2350 (c409 s h eq) (add 1579 (c336 s h eq) (add 1576 (c334 s h eq) (add 1650 (c359 s h eq) (add 1647 (c357 s h eq) (add 2037 (c406 s h eq) (add 1749 (c385 s h eq) (add 1746 (c382 s h eq) (add 1743 (c379 s h eq) (add 1737 (c376 s h eq) (add 1605 (c347 s h eq) (add 1602 (c344 s h eq) (add 1599 (c341 s h eq) (add 1593 (c338 s h eq) (add 1965 (c405 s h eq) (add 1578 (c335 s h eq) (add 1575 (c333 s h eq) (add 1581 (c635 s h eq) (add 1653 (c633 s h eq) (add 1661 (c362 s h eq) (add 1784 (c396 s h eq) (add 1787 (c397 s h eq) (add 1781 (c395 s h eq) (add 1652 (c361 s h eq) (add 1790 (c398 s h eq) (add 1775 (c394 s h eq) (add 1772 (c393 s h eq) (add 1655 (c636 s h eq) (add 1769 (c392 s h eq) (add 1766 (c391 s h eq) (add 1763 (c390 s h eq) (add 1760 (c389 s h eq) (add 1631 (c356 s h eq) (add 1757 (c388 s h eq) (add 1628 (c355 s h eq) (add 1625 (c354 s h eq) (add 2393 (c412 s h eq) (add 1751 (c387 s h eq) (add 1622 (c353 s h eq) (add 1748 (c384 s h eq) (add 1619 (c352 s h eq) (add 2051 (c407 s h eq) (add 1745 (c381 s h eq) (add 1616 (c351 s h eq) (add 2387 (c411 s h eq) (add 1613 (c350 s h eq) (add 1739 (c378 s h eq) (add 1607 (c349 s h eq) (add 1604 (c346 s h eq) (add 1601 (c343 s h eq) (add 1595 (c340 s h eq) (add 1841 (c404 s h eq) (add 1838 (c403 s h eq) (add 1580 (c337 s h eq) (add 1835 (c402 s h eq) (add 1832 (c401 s h eq) (add 1703 (c375 s h eq) (add 1829 (c400 s h eq) (add 1700 (c374 s h eq) (add 1697 (c373 s h eq) (add 1694 (c372 s h eq) (add 1691 (c371 s h eq) (add 1688 (c370 s h eq) (add 1685 (c369 s h eq) (add 1679 (c368 s h eq) (add 1676 (c367 s h eq) (add 2060 (c408 s h eq) (add 1673 (c366 s h eq) (add 1670 (c365 s h eq) (add 1796 (c399 s h eq) (add 1667 (c364 s h eq) (add 1664 (c363 s h eq) (add 515 (c669 s h eq) (add 1569 (c620 s h eq) (add 1570 (c622 s h eq) (add 1582 (c623 s h eq) (add 1571 (c624 s h eq) (add 1577 (c659 s h eq) (add 1649 (c662 s h eq) (add 1643 (c673 s h eq) (add 1559 (c8 s h) (add 1557 (c429 s h eq) (add 1558 (c501 s h eq) (add 1641 (c6 s h) (add 1642 (c505 s h eq) (add 1654 (c506 s h eq) (add 0 (c7 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c675 : Cut (present s) 0 (2^1583) := propagate (add 514 (c672 s h eq) (add 0 (c674 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c676 : Cut (present s) (2^1570) 0 := propagate (add 1583 (c675 s h eq) (add 0 (c433 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c677 : Cut (present s) (2^1582) 0 := propagate (add 1583 (c675 s h eq) (add 0 (c439 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c678 : Cut (present s) (2^855) 0 := propagate (add 1583 (c675 s h eq) (add 0 (c467 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c679 : Cut (present s) (2^898) 0 := propagate (add 1583 (c675 s h eq) (add 0 (c471 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c680 : Cut (present s) (2^857) 0 := propagate (add 1583 (c675 s h eq) (add 0 (c481 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c681 : Cut (present s) (2^1569) 0 := propagate (add 1583 (c675 s h eq) (add 0 (c498 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c682 : Cut (present s) (2^129) 0 := propagate (add 1583 (c675 s h eq) (add 0 (c547 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c683 : Cut (present s) (2^130) 0 := propagate (add 1583 (c675 s h eq) (add 0 (c565 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c684 : Cut (present s) (2^515) 0 := propagate (add 1583 (c675 s h eq) (add 0 (c625 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c685 : Cut (present s) (2^514) 0 := propagate (add 1583 (c675 s h eq) (add 0 (c632 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c686 : Cut (present s) (2^450 ||| 2^511 ||| 2^833 ||| 2^1060 ||| 2^1641) (2^891 ||| 2^825 ||| 2^124 ||| 2^123) := propagate (add 1648 (c358 s h eq) (add 1651 (c360 s h eq) (add 1750 (c386 s h eq) (add 1747 (c383 s h eq) (add 1744 (c380 s h eq) (add 1738 (c377 s h eq) (add 2374 (c410 s h eq) (add 1606 (c348 s h eq) (add 1603 (c345 s h eq) (add 1600 (c342 s h eq) (add 1594 (c339 s h eq) (add 2350 (c409 s h eq) (add 1579 (c336 s h eq) (add 1576 (c334 s h eq) (add 1570 (c676 s h eq) (add 1582 (c677 s h eq) (add 1583 (c675 s h eq) (add 1032 (c316 s h eq) (add 1035 (c319 s h eq) (add 915 (c284 s h eq) (add 801 (c262 s h eq) (add 807 (c265 s h eq) (add 936 (c291 s h eq) (add 1323 (c331 s h eq) (add 939 (c294 s h eq) (add 855 (c678 s h eq) (add 1233 (c329 s h eq) (add 849 (c271 s h eq) (add 852 (c274 s h eq) (add 1011 (c310 s h eq) (add 987 (c303 s h eq) (add 9 (c11 s h eq) (add 15 (c13 s h eq) (add 18 (c15 s h eq) (add 21 (c17 s h eq) (add 27 (c19 s h eq) (add 30 (c21 s h eq) (add 33 (c23 s h eq) (add 36 (c25 s h eq) (add 39 (c27 s h eq) (add 42 (c29 s h eq) (add 45 (c31 s h eq) (add 84 (c33 s h eq) (add 93 (c35 s h eq) (add 99 (c37 s h eq) (add 102 (c39 s h eq) (add 105 (c41 s h eq) (add 108 (c43 s h eq) (add 111 (c45 s h eq) (add 114 (c47 s h eq) (add 117 (c49 s h eq) (add 120 (c51 s h eq) (add 126 (c53 s h eq) (add 129 (c682 s h eq) (add 132 (c55 s h eq) (add 135 (c57 s h eq) (add 138 (c59 s h eq) (add 141 (c61 s h eq) (add 144 (c63 s h eq) (add 147 (c65 s h eq) (add 150 (c67 s h eq) (add 156 (c69 s h eq) (add 159 (c71 s h eq) (add 162 (c73 s h eq) (add 165 (c75 s h eq) (add 168 (c77 s h eq) (add 171 (c79 s h eq) (add 174 (c81 s h eq) (add 177 (c83 s h eq) (add 180 (c85 s h eq) (add 183 (c87 s h eq) (add 186 (c89 s h eq) (add 189 (c91 s h eq) (add 195 (c93 s h eq) (add 198 (c95 s h eq) (add 201 (c97 s h eq) (add 204 (c99 s h eq) (add 207 (c101 s h eq) (add 210 (c103 s h eq) (add 213 (c105 s h eq) (add 216 (c107 s h eq) (add 219 (c109 s h eq) (add 222 (c111 s h eq) (add 225 (c113 s h eq) (add 228 (c115 s h eq) (add 231 (c117 s h eq) (add 234 (c119 s h eq) (add 237 (c121 s h eq) (add 240 (c123 s h eq) (add 243 (c125 s h eq) (add 246 (c127 s h eq) (add 249 (c129 s h eq) (add 252 (c131 s h eq) (add 255 (c133 s h eq) (add 258 (c134 s h eq) (add 261 (c136 s h eq) (add 264 (c137 s h eq) (add 267 (c139 s h eq) (add 270 (c141 s h eq) (add 273 (c143 s h eq) (add 276 (c145 s h eq) (add 279 (c147 s h eq) (add 282 (c148 s h eq) (add 285 (c150 s h eq) (add 288 (c151 s h eq) (add 351 (c183 s h eq) (add 294 (c153 s h eq) (add 297 (c154 s h eq) (add 300 (c156 s h eq) (add 348 (c181 s h eq) (add 312 (c159 s h eq) (add 315 (c161 s h eq) (add 318 (c163 s h eq) (add 321 (c165 s h eq) (add 324 (c167 s h eq) (add 327 (c169 s h eq) (add 336 (c173 s h eq) (add 339 (c175 s h eq) (add 342 (c177 s h eq) (add 345 (c179 s h eq) (add 10 (c12 s h eq) (add 16 (c14 s h eq) (add 19 (c16 s h eq) (add 22 (c18 s h eq) (add 28 (c20 s h eq) (add 31 (c22 s h eq) (add 34 (c24 s h eq) (add 37 (c26 s h eq) (add 40 (c28 s h eq) (add 43 (c30 s h eq) (add 46 (c32 s h eq) (add 85 (c34 s h eq) (add 94 (c36 s h eq) (add 100 (c38 s h eq) (add 103 (c40 s h eq) (add 106 (c42 s h eq) (add 109 (c44 s h eq) (add 112 (c46 s h eq) (add 115 (c48 s h eq) (add 118 (c50 s h eq) (add 121 (c52 s h eq) (add 127 (c54 s h eq) (add 130 (c683 s h eq) (add 133 (c56 s h eq) (add 136 (c58 s h eq) (add 139 (c60 s h eq) (add 142 (c62 s h eq) (add 145 (c64 s h eq) (add 148 (c66 s h eq) (add 151 (c68 s h eq) (add 157 (c70 s h eq) (add 160 (c72 s h eq) (add 163 (c74 s h eq) (add 166 (c76 s h eq) (add 169 (c78 s h eq) (add 172 (c80 s h eq) (add 175 (c82 s h eq) (add 178 (c84 s h eq) (add 181 (c86 s h eq) (add 184 (c88 s h eq) (add 187 (c90 s h eq) (add 190 (c92 s h eq) (add 196 (c94 s h eq) (add 199 (c96 s h eq) (add 202 (c98 s h eq) (add 205 (c100 s h eq) (add 208 (c102 s h eq) (add 211 (c104 s h eq) (add 214 (c106 s h eq) (add 217 (c108 s h eq) (add 220 (c110 s h eq) (add 223 (c112 s h eq) (add 226 (c114 s h eq) (add 229 (c116 s h eq) (add 232 (c118 s h eq) (add 235 (c120 s h eq) (add 238 (c122 s h eq) (add 241 (c124 s h eq) (add 244 (c126 s h eq) (add 247 (c128 s h eq) (add 250 (c130 s h eq) (add 253 (c132 s h eq) (add 259 (c135 s h eq) (add 265 (c138 s h eq) (add 268 (c140 s h eq) (add 271 (c142 s h eq) (add 274 (c144 s h eq) (add 277 (c146 s h eq) (add 283 (c149 s h eq) (add 289 (c152 s h eq) (add 298 (c155 s h eq) (add 301 (c157 s h eq) (add 355 (c184 s h eq) (add 349 (c182 s h eq) (add 310 (c158 s h eq) (add 313 (c160 s h eq) (add 316 (c162 s h eq) (add 319 (c164 s h eq) (add 322 (c166 s h eq) (add 325 (c168 s h eq) (add 328 (c170 s h eq) (add 331 (c171 s h eq) (add 334 (c172 s h eq) (add 337 (c174 s h eq) (add 340 (c176 s h eq) (add 343 (c178 s h eq) (add 346 (c180 s h eq) (add 307 (c570 s h eq) (add 304 (c569 s h eq) (add 295 (c568 s h eq) (add 303 (c550 s h eq) (add 291 (c549 s h eq) (add 846 (c483 s h eq) (add 1642 (c505 s h eq) (add 1654 (c506 s h eq) (add 1558 (c7 s h) (add 72 (c614 s h eq) (add 153 (c615 s h eq) (add 831 (c449 s h eq) (add 51 (c571 s h eq) (add 54 (c572 s h eq) (add 57 (c573 s h eq) (add 60 (c574 s h eq) (add 63 (c575 s h eq) (add 66 (c576 s h eq) (add 69 (c577 s h eq) (add 75 (c578 s h eq) (add 87 (c580 s h eq) (add 90 (c581 s h eq) (add 52 (c583 s h eq) (add 58 (c585 s h eq) (add 61 (c586 s h eq) (add 64 (c587 s h eq) (add 67 (c588 s h eq) (add 70 (c589 s h eq) (add 76 (c591 s h eq) (add 88 (c593 s h eq) (add 843 (c3 s h) (add 81 (c579 s h eq) (add 154 (c619 s h eq) (add 78 (c9 s h) (add 82 (c561 s h eq) (add 292 (c567 s h eq) (add 73 (c590 s h eq) (add 79 (c592 s h eq) (add 91 (c594 s h eq) (add 55 (c618 s h eq) (add 0 (c10 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c687 : Cut (present s) (2^450 ||| 2^511 ||| 2^1641) (2^513) := propagate (add 1648 (c358 s h eq) (add 1651 (c360 s h eq) (add 1750 (c386 s h eq) (add 1747 (c383 s h eq) (add 1744 (c380 s h eq) (add 1738 (c377 s h eq) (add 2374 (c410 s h eq) (add 1606 (c348 s h eq) (add 1603 (c345 s h eq) (add 1600 (c342 s h eq) (add 1594 (c339 s h eq) (add 2350 (c409 s h eq) (add 1579 (c336 s h eq) (add 1576 (c334 s h eq) (add 1570 (c676 s h eq) (add 1582 (c677 s h eq) (add 1583 (c675 s h eq) (add 515 (c684 s h eq) (add 898 (c679 s h eq) (add 1034 (c318 s h eq) (add 1037 (c321 s h eq) (add 917 (c286 s h eq) (add 803 (c264 s h eq) (add 809 (c267 s h eq) (add 938 (c293 s h eq) (add 941 (c296 s h eq) (add 857 (c680 s h eq) (add 2387 (c411 s h eq) (add 851 (c273 s h eq) (add 854 (c276 s h eq) (add 2393 (c412 s h eq) (add 1013 (c312 s h eq) (add 989 (c305 s h eq) (add 1032 (c316 s h eq) (add 1035 (c319 s h eq) (add 915 (c284 s h eq) (add 801 (c262 s h eq) (add 807 (c265 s h eq) (add 936 (c291 s h eq) (add 1323 (c331 s h eq) (add 939 (c294 s h eq) (add 855 (c678 s h eq) (add 1233 (c329 s h eq) (add 849 (c271 s h eq) (add 852 (c274 s h eq) (add 1011 (c310 s h eq) (add 987 (c303 s h eq) (add 9 (c11 s h eq) (add 15 (c13 s h eq) (add 18 (c15 s h eq) (add 21 (c17 s h eq) (add 27 (c19 s h eq) (add 30 (c21 s h eq) (add 33 (c23 s h eq) (add 36 (c25 s h eq) (add 39 (c27 s h eq) (add 42 (c29 s h eq) (add 45 (c31 s h eq) (add 84 (c33 s h eq) (add 93 (c35 s h eq) (add 99 (c37 s h eq) (add 102 (c39 s h eq) (add 105 (c41 s h eq) (add 108 (c43 s h eq) (add 111 (c45 s h eq) (add 114 (c47 s h eq) (add 117 (c49 s h eq) (add 120 (c51 s h eq) (add 126 (c53 s h eq) (add 129 (c682 s h eq) (add 132 (c55 s h eq) (add 135 (c57 s h eq) (add 138 (c59 s h eq) (add 141 (c61 s h eq) (add 144 (c63 s h eq) (add 147 (c65 s h eq) (add 150 (c67 s h eq) (add 156 (c69 s h eq) (add 159 (c71 s h eq) (add 162 (c73 s h eq) (add 165 (c75 s h eq) (add 168 (c77 s h eq) (add 171 (c79 s h eq) (add 174 (c81 s h eq) (add 177 (c83 s h eq) (add 180 (c85 s h eq) (add 183 (c87 s h eq) (add 186 (c89 s h eq) (add 189 (c91 s h eq) (add 195 (c93 s h eq) (add 198 (c95 s h eq) (add 201 (c97 s h eq) (add 204 (c99 s h eq) (add 207 (c101 s h eq) (add 210 (c103 s h eq) (add 213 (c105 s h eq) (add 216 (c107 s h eq) (add 219 (c109 s h eq) (add 222 (c111 s h eq) (add 225 (c113 s h eq) (add 228 (c115 s h eq) (add 231 (c117 s h eq) (add 234 (c119 s h eq) (add 237 (c121 s h eq) (add 240 (c123 s h eq) (add 243 (c125 s h eq) (add 246 (c127 s h eq) (add 249 (c129 s h eq) (add 252 (c131 s h eq) (add 255 (c133 s h eq) (add 258 (c134 s h eq) (add 261 (c136 s h eq) (add 264 (c137 s h eq) (add 267 (c139 s h eq) (add 270 (c141 s h eq) (add 273 (c143 s h eq) (add 276 (c145 s h eq) (add 279 (c147 s h eq) (add 282 (c148 s h eq) (add 285 (c150 s h eq) (add 288 (c151 s h eq) (add 351 (c183 s h eq) (add 294 (c153 s h eq) (add 297 (c154 s h eq) (add 300 (c156 s h eq) (add 348 (c181 s h eq) (add 312 (c159 s h eq) (add 315 (c161 s h eq) (add 318 (c163 s h eq) (add 321 (c165 s h eq) (add 324 (c167 s h eq) (add 327 (c169 s h eq) (add 336 (c173 s h eq) (add 339 (c175 s h eq) (add 342 (c177 s h eq) (add 345 (c179 s h eq) (add 10 (c12 s h eq) (add 16 (c14 s h eq) (add 19 (c16 s h eq) (add 22 (c18 s h eq) (add 28 (c20 s h eq) (add 31 (c22 s h eq) (add 34 (c24 s h eq) (add 37 (c26 s h eq) (add 40 (c28 s h eq) (add 43 (c30 s h eq) (add 46 (c32 s h eq) (add 85 (c34 s h eq) (add 94 (c36 s h eq) (add 100 (c38 s h eq) (add 103 (c40 s h eq) (add 106 (c42 s h eq) (add 109 (c44 s h eq) (add 112 (c46 s h eq) (add 115 (c48 s h eq) (add 118 (c50 s h eq) (add 121 (c52 s h eq) (add 127 (c54 s h eq) (add 130 (c683 s h eq) (add 133 (c56 s h eq) (add 136 (c58 s h eq) (add 139 (c60 s h eq) (add 142 (c62 s h eq) (add 145 (c64 s h eq) (add 148 (c66 s h eq) (add 151 (c68 s h eq) (add 157 (c70 s h eq) (add 160 (c72 s h eq) (add 163 (c74 s h eq) (add 166 (c76 s h eq) (add 169 (c78 s h eq) (add 172 (c80 s h eq) (add 175 (c82 s h eq) (add 178 (c84 s h eq) (add 181 (c86 s h eq) (add 184 (c88 s h eq) (add 187 (c90 s h eq) (add 190 (c92 s h eq) (add 196 (c94 s h eq) (add 199 (c96 s h eq) (add 202 (c98 s h eq) (add 205 (c100 s h eq) (add 208 (c102 s h eq) (add 211 (c104 s h eq) (add 214 (c106 s h eq) (add 217 (c108 s h eq) (add 220 (c110 s h eq) (add 223 (c112 s h eq) (add 226 (c114 s h eq) (add 229 (c116 s h eq) (add 232 (c118 s h eq) (add 235 (c120 s h eq) (add 238 (c122 s h eq) (add 241 (c124 s h eq) (add 244 (c126 s h eq) (add 247 (c128 s h eq) (add 250 (c130 s h eq) (add 253 (c132 s h eq) (add 259 (c135 s h eq) (add 265 (c138 s h eq) (add 268 (c140 s h eq) (add 271 (c142 s h eq) (add 274 (c144 s h eq) (add 277 (c146 s h eq) (add 283 (c149 s h eq) (add 289 (c152 s h eq) (add 298 (c155 s h eq) (add 301 (c157 s h eq) (add 355 (c184 s h eq) (add 349 (c182 s h eq) (add 310 (c158 s h eq) (add 313 (c160 s h eq) (add 316 (c162 s h eq) (add 319 (c164 s h eq) (add 322 (c166 s h eq) (add 325 (c168 s h eq) (add 328 (c170 s h eq) (add 331 (c171 s h eq) (add 334 (c172 s h eq) (add 337 (c174 s h eq) (add 340 (c176 s h eq) (add 343 (c178 s h eq) (add 346 (c180 s h eq) (add 1642 (c505 s h eq) (add 1654 (c506 s h eq) (add 1558 (c7 s h) (add 72 (c614 s h eq) (add 153 (c615 s h eq) (add 509 (c670 s h eq) (add 825 (c526 s h eq) (add 827 (c527 s h eq) (add 838 (c528 s h eq) (add 893 (c532 s h eq) (add 123 (c546 s h eq) (add 124 (c564 s h eq) (add 892 (c531 s h eq) (add 891 (c530 s h eq) (add 1060 (c649 s h eq) (add 848 (c475 s h eq) (add 846 (c483 s h eq) (add 291 (c549 s h eq) (add 303 (c550 s h eq) (add 295 (c568 s h eq) (add 304 (c569 s h eq) (add 307 (c570 s h eq) (add 833 (c686 s h eq) (add 845 (c5 s h) (add 843 (c460 s h eq) (add 75 (c542 s h eq) (add 81 (c543 s h eq) (add 87 (c544 s h eq) (add 76 (c559 s h eq) (add 88 (c562 s h eq) (add 831 (c3 s h) (add 51 (c534 s h eq) (add 54 (c535 s h eq) (add 57 (c536 s h eq) (add 60 (c537 s h eq) (add 63 (c538 s h eq) (add 66 (c539 s h eq) (add 69 (c540 s h eq) (add 90 (c545 s h eq) (add 52 (c551 s h eq) (add 58 (c553 s h eq) (add 61 (c554 s h eq) (add 64 (c555 s h eq) (add 67 (c556 s h eq) (add 70 (c557 s h eq) (add 154 (c617 s h eq) (add 78 (c9 s h) (add 82 (c561 s h eq) (add 292 (c567 s h eq) (add 73 (c558 s h eq) (add 79 (c560 s h eq) (add 91 (c563 s h eq) (add 55 (c616 s h eq) (add 0 (c10 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c688 : Cut (present s) (2^450 ||| 2^1641) (2^513) := propagate (add 855 (c678 s h eq) (add 898 (c679 s h eq) (add 515 (c684 s h eq) (add 499 (c204 s h eq) (add 490 (c200 s h eq) (add 607 (c236 s h eq) (add 463 (c196 s h eq) (add 703 (c255 s h eq) (add 697 (c251 s h eq) (add 1282 (c330 s h eq) (add 559 (c227 s h eq) (add 1327 (c332 s h eq) (add 427 (c191 s h eq) (add 553 (c223 s h eq) (add 679 (c246 s h eq) (add 418 (c187 s h eq) (add 535 (c217 s h eq) (add 523 (c212 s h eq) (add 517 (c208 s h eq) (add 514 (c685 s h eq) (add 511 (c687 s h eq) (add 508 (c1 s h) (add 825 (c415 s h eq) (add 827 (c416 s h eq) (add 838 (c427 s h eq) (add 892 (c444 s h eq) (add 1060 (c472 s h eq) (add 512 (c656 s h eq) (add 891 (c438 s h eq) (add 893 (c452 s h eq) (add 0 (c649 s h eq) (nil (present s))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c689 : Cut (present s) (2^508) (2^513 ||| 2^450) := propagate (add 515 (c684 s h eq) (add 516 (c207 s h eq) (add 519 (c210 s h eq) (add 648 (c242 s h eq) (add 522 (c211 s h eq) (add 525 (c214 s h eq) (add 654 (c243 s h eq) (add 531 (c215 s h eq) (add 405 (c185 s h eq) (add 534 (c216 s h eq) (add 537 (c219 s h eq) (add 540 (c220 s h eq) (add 417 (c186 s h eq) (add 546 (c221 s h eq) (add 675 (c244 s h eq) (add 1965 (c405 s h eq) (add 1323 (c331 s h eq) (add 678 (c245 s h eq) (add 423 (c189 s h eq) (add 552 (c222 s h eq) (add 681 (c248 s h eq) (add 426 (c190 s h eq) (add 555 (c225 s h eq) (add 684 (c249 s h eq) (add 429 (c193 s h eq) (add 558 (c226 s h eq) (add 561 (c229 s h eq) (add 564 (c230 s h eq) (add 696 (c250 s h eq) (add 441 (c194 s h eq) (add 570 (c231 s h eq) (add 699 (c253 s h eq) (add 702 (c254 s h eq) (add 705 (c257 s h eq) (add 708 (c258 s h eq) (add 585 (c232 s h eq) (add 459 (c195 s h eq) (add 1233 (c329 s h eq) (add 720 (c259 s h eq) (add 465 (c197 s h eq) (add 594 (c233 s h eq) (add 468 (c198 s h eq) (add 726 (c260 s h eq) (add 603 (c234 s h eq) (add 606 (c235 s h eq) (add 609 (c238 s h eq) (add 612 (c239 s h eq) (add 489 (c199 s h eq) (add 618 (c240 s h eq) (add 495 (c202 s h eq) (add 498 (c203 s h eq) (add 2037 (c406 s h eq) (add 501 (c206 s h eq) (add 630 (c241 s h eq) (add 462 (c414 s h eq) (add 507 (c420 s h eq) (add 512 (c656 s h eq) (add 510 (c425 s h eq) (add 474 (c424 s h eq) (add 0 (c0 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c690 : Cut (present s) 0 (2^513 ||| 2^450) := propagate (add 499 (c204 s h eq) (add 490 (c200 s h eq) (add 607 (c236 s h eq) (add 463 (c196 s h eq) (add 703 (c255 s h eq) (add 697 (c251 s h eq) (add 1282 (c330 s h eq) (add 559 (c227 s h eq) (add 1327 (c332 s h eq) (add 427 (c191 s h eq) (add 553 (c223 s h eq) (add 679 (c246 s h eq) (add 418 (c187 s h eq) (add 535 (c217 s h eq) (add 523 (c212 s h eq) (add 517 (c208 s h eq) (add 514 (c685 s h eq) (add 515 (c684 s h eq) (add 508 (c689 s h eq) (add 511 (c657 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c691 : Cut (present s) (2^1641) (2^513) := propagate (add 450 (c688 s h eq) (add 0 (c690 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c692 : Cut (present s) (2^513) 0 := propagate (add 514 (c685 s h eq) (add 517 (c208 s h eq) (add 523 (c212 s h eq) (add 535 (c217 s h eq) (add 418 (c187 s h eq) (add 679 (c246 s h eq) (add 553 (c223 s h eq) (add 427 (c191 s h eq) (add 1327 (c332 s h eq) (add 559 (c227 s h eq) (add 1282 (c330 s h eq) (add 697 (c251 s h eq) (add 703 (c255 s h eq) (add 463 (c196 s h eq) (add 607 (c236 s h eq) (add 490 (c200 s h eq) (add 499 (c204 s h eq) (add 515 (c684 s h eq) (add 518 (c209 s h eq) (add 2060 (c408 s h eq) (add 524 (c213 s h eq) (add 536 (c218 s h eq) (add 419 (c188 s h eq) (add 680 (c247 s h eq) (add 554 (c224 s h eq) (add 428 (c192 s h eq) (add 560 (c228 s h eq) (add 698 (c252 s h eq) (add 704 (c256 s h eq) (add 2051 (c407 s h eq) (add 608 (c237 s h eq) (add 500 (c205 s h eq) (add 491 (c201 s h eq) (add 508 (c422 s h eq) (add 509 (c525 s h eq) (add 511 (c1 s h) (add 512 (c518 s h eq) (add 464 (c522 s h eq) (add 0 (c2 s h) (nil (present s))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c693 : Cut (present s) (2^1641) 0 := propagate (add 513 (c692 s h eq) (add 0 (c691 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c694 : Cut (present s) 0 (2^450) := propagate (add 513 (c692 s h eq) (add 0 (c690 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c695 : Cut (present s) 0 (2^1557) := propagate (add 1641 (c693 s h eq) (add 1650 (c359 s h eq) (add 1647 (c357 s h eq) (add 2037 (c406 s h eq) (add 1749 (c385 s h eq) (add 1746 (c382 s h eq) (add 1743 (c379 s h eq) (add 1737 (c376 s h eq) (add 1605 (c347 s h eq) (add 1602 (c344 s h eq) (add 1599 (c341 s h eq) (add 1593 (c338 s h eq) (add 1569 (c681 s h eq) (add 1965 (c405 s h eq) (add 1578 (c335 s h eq) (add 1575 (c333 s h eq) (add 1581 (c635 s h eq) (add 1653 (c633 s h eq) (add 0 (c6 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c696 : Cut (present s) (2^1558) 0 := propagate (add 1557 (c695 s h eq) (add 0 (c428 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c697 : Cut (present s) (2^1654) 0 := propagate (add 1557 (c695 s h eq) (add 1583 (c675 s h eq) (add 0 (c486 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c698 : Cut (present s) (2^72) 0 := propagate (add 1557 (c695 s h eq) (add 1583 (c675 s h eq) (add 0 (c541 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c699 : Cut (present s) (2^838) 0 := propagate (add 1557 (c695 s h eq) (add 450 (c694 s h eq) (add 0 (c626 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c700 : Cut (present s) 0 (2^1642) := propagate (add 1654 (c697 s h eq) (add 1648 (c358 s h eq) (add 1651 (c360 s h eq) (add 1750 (c386 s h eq) (add 1747 (c383 s h eq) (add 1744 (c380 s h eq) (add 1738 (c377 s h eq) (add 2374 (c410 s h eq) (add 1606 (c348 s h eq) (add 1603 (c345 s h eq) (add 1600 (c342 s h eq) (add 1594 (c339 s h eq) (add 1558 (c696 s h eq) (add 2350 (c409 s h eq) (add 1579 (c336 s h eq) (add 1576 (c334 s h eq) (add 1570 (c676 s h eq) (add 1582 (c677 s h eq) (add 0 (c7 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c701 : Cut (present s) (2^154) 0 := propagate (add 1642 (c700 s h eq) (add 0 (c566 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c702 : Cut (present s) (2^511) 0 := propagate (add 515 (c684 s h eq) (add 513 (c692 s h eq) (add 838 (c699 s h eq) (add 898 (c679 s h eq) (add 1034 (c318 s h eq) (add 1037 (c321 s h eq) (add 917 (c286 s h eq) (add 803 (c264 s h eq) (add 809 (c267 s h eq) (add 938 (c293 s h eq) (add 941 (c296 s h eq) (add 857 (c680 s h eq) (add 2387 (c411 s h eq) (add 851 (c273 s h eq) (add 854 (c276 s h eq) (add 2393 (c412 s h eq) (add 1013 (c312 s h eq) (add 989 (c305 s h eq) (add 1032 (c316 s h eq) (add 1035 (c319 s h eq) (add 915 (c284 s h eq) (add 801 (c262 s h eq) (add 807 (c265 s h eq) (add 936 (c291 s h eq) (add 1323 (c331 s h eq) (add 939 (c294 s h eq) (add 855 (c678 s h eq) (add 1233 (c329 s h eq) (add 849 (c271 s h eq) (add 852 (c274 s h eq) (add 1011 (c310 s h eq) (add 987 (c303 s h eq) (add 9 (c11 s h eq) (add 15 (c13 s h eq) (add 18 (c15 s h eq) (add 21 (c17 s h eq) (add 27 (c19 s h eq) (add 30 (c21 s h eq) (add 33 (c23 s h eq) (add 36 (c25 s h eq) (add 39 (c27 s h eq) (add 42 (c29 s h eq) (add 45 (c31 s h eq) (add 72 (c698 s h eq) (add 84 (c33 s h eq) (add 93 (c35 s h eq) (add 99 (c37 s h eq) (add 102 (c39 s h eq) (add 105 (c41 s h eq) (add 108 (c43 s h eq) (add 111 (c45 s h eq) (add 114 (c47 s h eq) (add 117 (c49 s h eq) (add 120 (c51 s h eq) (add 126 (c53 s h eq) (add 129 (c682 s h eq) (add 132 (c55 s h eq) (add 135 (c57 s h eq) (add 138 (c59 s h eq) (add 141 (c61 s h eq) (add 144 (c63 s h eq) (add 147 (c65 s h eq) (add 150 (c67 s h eq) (add 156 (c69 s h eq) (add 159 (c71 s h eq) (add 162 (c73 s h eq) (add 165 (c75 s h eq) (add 168 (c77 s h eq) (add 171 (c79 s h eq) (add 174 (c81 s h eq) (add 177 (c83 s h eq) (add 180 (c85 s h eq) (add 183 (c87 s h eq) (add 186 (c89 s h eq) (add 189 (c91 s h eq) (add 195 (c93 s h eq) (add 198 (c95 s h eq) (add 201 (c97 s h eq) (add 204 (c99 s h eq) (add 207 (c101 s h eq) (add 210 (c103 s h eq) (add 213 (c105 s h eq) (add 216 (c107 s h eq) (add 219 (c109 s h eq) (add 222 (c111 s h eq) (add 225 (c113 s h eq) (add 228 (c115 s h eq) (add 231 (c117 s h eq) (add 234 (c119 s h eq) (add 237 (c121 s h eq) (add 240 (c123 s h eq) (add 243 (c125 s h eq) (add 246 (c127 s h eq) (add 249 (c129 s h eq) (add 252 (c131 s h eq) (add 255 (c133 s h eq) (add 258 (c134 s h eq) (add 261 (c136 s h eq) (add 264 (c137 s h eq) (add 267 (c139 s h eq) (add 270 (c141 s h eq) (add 273 (c143 s h eq) (add 276 (c145 s h eq) (add 279 (c147 s h eq) (add 282 (c148 s h eq) (add 285 (c150 s h eq) (add 288 (c151 s h eq) (add 351 (c183 s h eq) (add 294 (c153 s h eq) (add 297 (c154 s h eq) (add 300 (c156 s h eq) (add 348 (c181 s h eq) (add 312 (c159 s h eq) (add 315 (c161 s h eq) (add 318 (c163 s h eq) (add 321 (c165 s h eq) (add 324 (c167 s h eq) (add 327 (c169 s h eq) (add 336 (c173 s h eq) (add 339 (c175 s h eq) (add 342 (c177 s h eq) (add 345 (c179 s h eq) (add 1557 (c695 s h eq) (add 450 (c694 s h eq) (add 10 (c12 s h eq) (add 16 (c14 s h eq) (add 19 (c16 s h eq) (add 22 (c18 s h eq) (add 28 (c20 s h eq) (add 31 (c22 s h eq) (add 34 (c24 s h eq) (add 37 (c26 s h eq) (add 40 (c28 s h eq) (add 43 (c30 s h eq) (add 46 (c32 s h eq) (add 85 (c34 s h eq) (add 154 (c701 s h eq) (add 94 (c36 s h eq) (add 100 (c38 s h eq) (add 103 (c40 s h eq) (add 106 (c42 s h eq) (add 109 (c44 s h eq) (add 112 (c46 s h eq) (add 115 (c48 s h eq) (add 118 (c50 s h eq) (add 121 (c52 s h eq) (add 127 (c54 s h eq) (add 130 (c683 s h eq) (add 133 (c56 s h eq) (add 136 (c58 s h eq) (add 139 (c60 s h eq) (add 142 (c62 s h eq) (add 145 (c64 s h eq) (add 148 (c66 s h eq) (add 151 (c68 s h eq) (add 157 (c70 s h eq) (add 160 (c72 s h eq) (add 163 (c74 s h eq) (add 166 (c76 s h eq) (add 169 (c78 s h eq) (add 172 (c80 s h eq) (add 175 (c82 s h eq) (add 178 (c84 s h eq) (add 181 (c86 s h eq) (add 184 (c88 s h eq) (add 187 (c90 s h eq) (add 190 (c92 s h eq) (add 196 (c94 s h eq) (add 199 (c96 s h eq) (add 202 (c98 s h eq) (add 205 (c100 s h eq) (add 208 (c102 s h eq) (add 211 (c104 s h eq) (add 214 (c106 s h eq) (add 217 (c108 s h eq) (add 220 (c110 s h eq) (add 223 (c112 s h eq) (add 226 (c114 s h eq) (add 229 (c116 s h eq) (add 232 (c118 s h eq) (add 235 (c120 s h eq) (add 238 (c122 s h eq) (add 241 (c124 s h eq) (add 244 (c126 s h eq) (add 247 (c128 s h eq) (add 250 (c130 s h eq) (add 253 (c132 s h eq) (add 259 (c135 s h eq) (add 265 (c138 s h eq) (add 268 (c140 s h eq) (add 271 (c142 s h eq) (add 274 (c144 s h eq) (add 277 (c146 s h eq) (add 283 (c149 s h eq) (add 289 (c152 s h eq) (add 298 (c155 s h eq) (add 301 (c157 s h eq) (add 355 (c184 s h eq) (add 349 (c182 s h eq) (add 310 (c158 s h eq) (add 313 (c160 s h eq) (add 316 (c162 s h eq) (add 319 (c164 s h eq) (add 322 (c166 s h eq) (add 325 (c168 s h eq) (add 328 (c170 s h eq) (add 331 (c171 s h eq) (add 334 (c172 s h eq) (add 337 (c174 s h eq) (add 340 (c176 s h eq) (add 343 (c178 s h eq) (add 346 (c180 s h eq) (add 509 (c670 s h eq) (add 825 (c526 s h eq) (add 827 (c527 s h eq) (add 893 (c532 s h eq) (add 123 (c546 s h eq) (add 124 (c564 s h eq) (add 892 (c531 s h eq) (add 891 (c530 s h eq) (add 1060 (c649 s h eq) (add 848 (c475 s h eq) (add 846 (c483 s h eq) (add 291 (c549 s h eq) (add 303 (c550 s h eq) (add 295 (c568 s h eq) (add 304 (c569 s h eq) (add 307 (c570 s h eq) (add 833 (c663 s h eq) (add 845 (c5 s h) (add 843 (c460 s h eq) (add 75 (c542 s h eq) (add 81 (c543 s h eq) (add 87 (c544 s h eq) (add 76 (c559 s h eq) (add 88 (c562 s h eq) (add 831 (c3 s h) (add 51 (c534 s h eq) (add 54 (c535 s h eq) (add 57 (c536 s h eq) (add 60 (c537 s h eq) (add 63 (c538 s h eq) (add 66 (c539 s h eq) (add 69 (c540 s h eq) (add 90 (c545 s h eq) (add 52 (c551 s h eq) (add 58 (c553 s h eq) (add 61 (c554 s h eq) (add 64 (c555 s h eq) (add 67 (c556 s h eq) (add 70 (c557 s h eq) (add 153 (c548 s h eq) (add 78 (c9 s h) (add 82 (c561 s h eq) (add 292 (c567 s h eq) (add 73 (c558 s h eq) (add 79 (c560 s h eq) (add 91 (c563 s h eq) (add 55 (c552 s h eq) (add 0 (c10 s h) (nil (present s)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c703 : Cut (present s) 0 (2^508) := propagate (add 511 (c702 s h eq) (add 499 (c204 s h eq) (add 490 (c200 s h eq) (add 607 (c236 s h eq) (add 463 (c196 s h eq) (add 703 (c255 s h eq) (add 697 (c251 s h eq) (add 1282 (c330 s h eq) (add 559 (c227 s h eq) (add 1327 (c332 s h eq) (add 427 (c191 s h eq) (add 553 (c223 s h eq) (add 679 (c246 s h eq) (add 418 (c187 s h eq) (add 535 (c217 s h eq) (add 523 (c212 s h eq) (add 517 (c208 s h eq) (add 514 (c685 s h eq) (add 0 (c1 s h) (nil (present s))))))))))))))))))))) (by decide +kernel)
include s h eq in
private theorem c704 : Cut (present s) (2^825) 0 := propagate (add 508 (c703 s h eq) (add 0 (c415 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c705 : Cut (present s) (2^827) 0 := propagate (add 508 (c703 s h eq) (add 0 (c416 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c706 : Cut (present s) (2^892) 0 := propagate (add 508 (c703 s h eq) (add 0 (c444 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c707 : Cut (present s) (2^1060) 0 := propagate (add 508 (c703 s h eq) (add 0 (c472 s h eq) (nil (present s)))) (by decide +kernel)
include s h eq in
private theorem c708 : Cut (present s) 0 (2^512) := propagate (add 508 (c703 s h eq) (add 513 (c692 s h eq) (add 515 (c684 s h eq) (add 0 (c656 s h eq) (nil (present s)))))) (by decide +kernel)
include s h eq in
private theorem c709 : Cut (present s) (2^891) 0 := propagate (add 512 (c708 s h eq) (add 508 (c703 s h eq) (add 0 (c438 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c710 : Cut (present s) (2^893) 0 := propagate (add 512 (c708 s h eq) (add 508 (c703 s h eq) (add 0 (c452 s h eq) (nil (present s))))) (by decide +kernel)
include s h eq in
private theorem c711 : Cut (present s) 0 0 := propagate (add 891 (c709 s h eq) (add 893 (c710 s h eq) (add 450 (c694 s h eq) (add 892 (c706 s h eq) (add 1060 (c707 s h eq) (add 855 (c678 s h eq) (add 898 (c679 s h eq) (add 838 (c699 s h eq) (add 827 (c705 s h eq) (add 825 (c704 s h eq) (add 0 (c649 s h eq) (nil (present s))))))))))))) (by decide +kernel)
include s h eq in
theorem close : False := c711 s h eq (Fits.empty _)
end LeapsInBounds.Proofs.BookRamseyDefectQuotient.Triad.Cohort.TrBatch14x46
