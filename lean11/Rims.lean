import Rim1
namespace Square11.Geometry.Scan
open Engine
set_option exponentiation.threshold 4096
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
def row2 : Rows := ([0, 4, 3], [0, 5, 1], [1, 6, 2], [3, 8, 7, 2])
def mask2 : Mask := ⟨42129251867670509621776416816,1329552604423350603679382531111451087,128175065884058897087623697180420538336884401949351181384194800802106500409154022440736061280829600060321693433305295139049591242773488841338952617663984952245358940542422664423928425863712788760817029613483744589054443147632394461774311360190034205956770158946183510381228162339729756397193443700635462662251110974907300474321948815410014148273415735983241348264347616466005799144549345901745281931956533167336233105810147986184872129448223628217908748269609453284710597669201341321897029536730950135236704504966442151262350533754034692056694787238135076715720868338897882747973250797261466395014376518144800639977553458030275597340260136936957647725796709047263202630825046323752713361463150711921713662525598110280545987599821804764168042330932237976455886688828101505872261542742470144166435344631772499770273986937230021342958919965228032304798045170856764688086615298856691716282724504019124171357192845244146227012020058305366933886422308648695416475335070036851042898143368551427620995865399556597950737979240949896484015470221239634871882456243091608726746514636638359259653127225412306916956677712641354618582377048600482543810117632,9,11⟩
theorem start2 : initCheck row2 mask2 = true := by decide +kernel
theorem diag2 : (List.range 11).all (fun x => !mask2.f.testBit (256*x+16*x+x)) = true := by decide +kernel
theorem faces2 : Records (startBoard row2 mask2.m) mask2 row2 := by
  intro G h bor _
  unfold row2 at bor
  obtain ⟨l,b,r,t⟩ := bor
  have u0 := triValid h 0 11 12 (by decide) (by decide) (by decide) (l.first 0 rfl).1
  have u1 := triValid h 1 13 12 (by decide) (by decide) (by decide) (r.first 1 rfl).1
  have u2 := triValid h 2 13 14 (by decide) (by decide) (by decide) (r.last 2 rfl).1
  have u3 := triValid h 3 11 14 (by decide) (by decide) (by decide) (l.last 3 rfl).1
  have u4 := triValid h 0 4 11 (by decide) (by decide) (by decide) (nextPair l.pairs).1.1
  have u5 := triValid h 4 3 11 (by decide) (by decide) (by decide) (nextPair (nextPair l.pairs).2).1.1
  have u6 := triValid h 0 5 12 (by decide) (by decide) (by decide) (nextPair b.pairs).1.1
  have u7 := triValid h 5 1 12 (by decide) (by decide) (by decide) (nextPair (nextPair b.pairs).2).1.1
  have u8 := triValid h 1 6 13 (by decide) (by decide) (by decide) (nextPair r.pairs).1.1
  have u9 := triValid h 6 2 13 (by decide) (by decide) (by decide) (nextPair (nextPair r.pairs).2).1.1
  have u10 := triValid h 3 8 14 (by decide) (by decide) (by decide) (nextPair t.pairs).1.1
  have u11 := triValid h 8 7 14 (by decide) (by decide) (by decide) (nextPair (nextPair t.pairs).2).1.1
  have u12 := triValid h 7 2 14 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair t.pairs).2).2).1.1
  exact (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits u0 u1) u2) u3) u4) u5) u6) u7) u8) u9) u10) u11) u12)
#print axioms faces2
#print axioms start2
end Square11.Geometry.Scan
namespace Square11.Geometry.Scan
open Engine
set_option exponentiation.threshold 4096
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
def row3 : Rows := ([0, 4, 3], [0, 5, 1], [1, 6, 2], [3, 9, 8, 7, 2])
def mask3 : Mask := ⟨167527988926943909424022912434224,1329574788308854616140652797128145871,128175065884058897546230416118882408700274346206131684011065158535673054977888794630175719717479465964468671336036102999066847969069752511421599493277909439453095485160776684568765621241287884469196162167330679337910257826145872583192190073890491240172859987075903285361614487221135639302442092610306704375720640527461903079408729490282524483420517264330076478711525508302908226455856312395717005969565084712666091892297281179641097636811284090072314579969811183418310815551738852543671682506976915997516162800376721865261694891254088551495064259828505874563971835477610886055131675299166348143052347219887409852013059988926723206926239572924481147115289375471517128884710389627402455187426333926973031388064706754543318639534785738183535746874249673732108714799576421174292757733062517794050730222460917452559366277079156522167816153331242340523163115773521493314001799716260054306749479226274101398348996828570304004313767964433990458872550339559307626054188939851406465016911252568060931752094483259075759547651788975869867320567400405642770081800541872459576554489162630656624206344029031010234169622595260799152643058243151629425708105728,10,10⟩
theorem start3 : initCheck row3 mask3 = true := by decide +kernel
theorem diag3 : (List.range 11).all (fun x => !mask3.f.testBit (256*x+16*x+x)) = true := by decide +kernel
theorem faces3 : Records (startBoard row3 mask3.m) mask3 row3 := by
  intro G h bor _
  unfold row3 at bor
  obtain ⟨l,b,r,t⟩ := bor
  have u0 := triValid h 0 11 12 (by decide) (by decide) (by decide) (l.first 0 rfl).1
  have u1 := triValid h 1 13 12 (by decide) (by decide) (by decide) (r.first 1 rfl).1
  have u2 := triValid h 2 13 14 (by decide) (by decide) (by decide) (r.last 2 rfl).1
  have u3 := triValid h 3 11 14 (by decide) (by decide) (by decide) (l.last 3 rfl).1
  have u4 := triValid h 0 4 11 (by decide) (by decide) (by decide) (nextPair l.pairs).1.1
  have u5 := triValid h 4 3 11 (by decide) (by decide) (by decide) (nextPair (nextPair l.pairs).2).1.1
  have u6 := triValid h 0 5 12 (by decide) (by decide) (by decide) (nextPair b.pairs).1.1
  have u7 := triValid h 5 1 12 (by decide) (by decide) (by decide) (nextPair (nextPair b.pairs).2).1.1
  have u8 := triValid h 1 6 13 (by decide) (by decide) (by decide) (nextPair r.pairs).1.1
  have u9 := triValid h 6 2 13 (by decide) (by decide) (by decide) (nextPair (nextPair r.pairs).2).1.1
  have u10 := triValid h 3 9 14 (by decide) (by decide) (by decide) (nextPair t.pairs).1.1
  have u11 := triValid h 9 8 14 (by decide) (by decide) (by decide) (nextPair (nextPair t.pairs).2).1.1
  have u12 := triValid h 8 7 14 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair t.pairs).2).2).1.1
  have u13 := triValid h 7 2 14 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair (nextPair t.pairs).2).2).2).1.1
  exact (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits u0 u1) u2) u3) u4) u5) u6) u7) u8) u9) u10) u11) u12) u13)
#print axioms faces3
#print axioms start3
end Square11.Geometry.Scan
namespace Square11.Geometry.Scan
open Engine
set_option exponentiation.threshold 4096
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
def row6 : Rows := ([0, 4, 3], [0, 5, 1], [1, 6, 7, 2], [3, 8, 7, 2])
def mask6 : Mask := ⟨42138327960902679899719008304,1329552604427581844050286633085106639,128175065884058897087623697180420538336884401949351181384194800802106500409154022440736061280829600060321930956530021257271396752951602151405384479012416264500823402999559779413710529872176338658403059421247693978265978762411373081170253515558818284547715767531617743547979975930851571408645165148969336326786127109894152576937563846802442173496802041970981084423423183914384711322363009347313408435857478197588229209644039727915084669732718664483402202129768631606992599658207501465837829568186600137564636944987126773321920349118475194363335176073897306386983375174070789714167763559317059243161446589751354884510483973908037761201260464915743531251202070068778938543763549413634456257258027862332390076675475704925695306988095573159419324960030777983090723311521087540363348519553865519678047655542150318222189478405864940783457082279488404287855806431388202834837761612682985303107443700538401374123143718128616517232048176436426726994274386341867186752978612829826586306480228312181169943006515442484313521374678034904863075198957724928877663462320877222571938253787769199514176088431658479223010536941941333549132855997300397635228663808,9,10⟩
theorem start6 : initCheck row6 mask6 = true := by decide +kernel
theorem diag6 : (List.range 11).all (fun x => !mask6.f.testBit (256*x+16*x+x)) = true := by decide +kernel
theorem faces6 : Records (startBoard row6 mask6.m) mask6 row6 := by
  intro G h bor _
  unfold row6 at bor
  obtain ⟨l,b,r,t⟩ := bor
  have u0 := triValid h 0 11 12 (by decide) (by decide) (by decide) (l.first 0 rfl).1
  have u1 := triValid h 1 13 12 (by decide) (by decide) (by decide) (r.first 1 rfl).1
  have u2 := triValid h 2 13 14 (by decide) (by decide) (by decide) (r.last 2 rfl).1
  have u3 := triValid h 3 11 14 (by decide) (by decide) (by decide) (l.last 3 rfl).1
  have u4 := triValid h 0 4 11 (by decide) (by decide) (by decide) (nextPair l.pairs).1.1
  have u5 := triValid h 4 3 11 (by decide) (by decide) (by decide) (nextPair (nextPair l.pairs).2).1.1
  have u6 := triValid h 0 5 12 (by decide) (by decide) (by decide) (nextPair b.pairs).1.1
  have u7 := triValid h 5 1 12 (by decide) (by decide) (by decide) (nextPair (nextPair b.pairs).2).1.1
  have u8 := triValid h 1 6 13 (by decide) (by decide) (by decide) (nextPair r.pairs).1.1
  have u9 := triValid h 6 7 13 (by decide) (by decide) (by decide) (nextPair (nextPair r.pairs).2).1.1
  have u10 := triValid h 7 2 13 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair r.pairs).2).2).1.1
  have u11 := triValid h 3 8 14 (by decide) (by decide) (by decide) (nextPair t.pairs).1.1
  have u12 := triValid h 8 7 14 (by decide) (by decide) (by decide) (nextPair (nextPair t.pairs).2).1.1
  have u13 := triValid h 7 2 14 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair t.pairs).2).2).1.1
  exact (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits u0 u1) u2) u3) u4) u5) u6) u7) u8) u9) u10) u11) u12) u13)
#print axioms faces6
#print axioms start6
end Square11.Geometry.Scan
namespace Square11.Geometry.Scan
open Engine
set_option exponentiation.threshold 4096
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
def row7 : Rows := ([0, 4, 3], [0, 5, 1], [1, 6, 7, 2], [3, 9, 8, 7, 2])
def mask7 : Mask := ⟨167527998003037141594300855025712,1329574788313085856511556899101801423,128175065884058897546230416118882408700274346206131684011065158535673054977888794630175719717479465964468908859260829117288653479247865821488031354626340751708559947617913799558547725249751434366782191975094628727121793440924851202588132229259275318763805595661337518528366300812257454313893814058640578040255656662448755182024344521674952508643903570317816214870601075751287138633669975841285132473466029742918087996131172921371310177095779126337808033829970361740592817540745012687612482538432565999844095240397406487321264706618529053801704648664268104235234342312783793021326188061221940991199417291493964096545990504804485370787239900903267030640694736493032864797648892717284198083221211077383707802214584349188467958923059506578787029503348213738743551422269407208783844709873913169562342533371295271011281768547791441608314315645502712506220877034052931460752946030086347893574198422793378601114947701454774294533796082565050251980402417252479396331832482644382008425248112328814480699235599144962122331047226060878246380296136890936775862806619658073421746228313761496878729305235277182540223481824560778083193537191851544517126651904,10,9⟩
theorem start7 : initCheck row7 mask7 = true := by decide +kernel
theorem diag7 : (List.range 11).all (fun x => !mask7.f.testBit (256*x+16*x+x)) = true := by decide +kernel
theorem faces7 : Records (startBoard row7 mask7.m) mask7 row7 := by
  intro G h bor _
  unfold row7 at bor
  obtain ⟨l,b,r,t⟩ := bor
  have u0 := triValid h 0 11 12 (by decide) (by decide) (by decide) (l.first 0 rfl).1
  have u1 := triValid h 1 13 12 (by decide) (by decide) (by decide) (r.first 1 rfl).1
  have u2 := triValid h 2 13 14 (by decide) (by decide) (by decide) (r.last 2 rfl).1
  have u3 := triValid h 3 11 14 (by decide) (by decide) (by decide) (l.last 3 rfl).1
  have u4 := triValid h 0 4 11 (by decide) (by decide) (by decide) (nextPair l.pairs).1.1
  have u5 := triValid h 4 3 11 (by decide) (by decide) (by decide) (nextPair (nextPair l.pairs).2).1.1
  have u6 := triValid h 0 5 12 (by decide) (by decide) (by decide) (nextPair b.pairs).1.1
  have u7 := triValid h 5 1 12 (by decide) (by decide) (by decide) (nextPair (nextPair b.pairs).2).1.1
  have u8 := triValid h 1 6 13 (by decide) (by decide) (by decide) (nextPair r.pairs).1.1
  have u9 := triValid h 6 7 13 (by decide) (by decide) (by decide) (nextPair (nextPair r.pairs).2).1.1
  have u10 := triValid h 7 2 13 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair r.pairs).2).2).1.1
  have u11 := triValid h 3 9 14 (by decide) (by decide) (by decide) (nextPair t.pairs).1.1
  have u12 := triValid h 9 8 14 (by decide) (by decide) (by decide) (nextPair (nextPair t.pairs).2).1.1
  have u13 := triValid h 8 7 14 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair t.pairs).2).2).1.1
  have u14 := triValid h 7 2 14 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair (nextPair t.pairs).2).2).2).1.1
  exact (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits u0 u1) u2) u3) u4) u5) u6) u7) u8) u9) u10) u11) u12) u13) u14)
#print axioms faces7
#print axioms start7
end Square11.Geometry.Scan
namespace Square11.Geometry.Scan
open Engine
set_option exponentiation.threshold 4096
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
def row10 : Rows := ([0, 4, 3], [0, 5, 1], [1, 6, 7, 2], [3, 9, 7, 8, 2])
def mask10 : Mask := ⟨86241219179156581747183040266288,1329574788312481393601749583977577423,128175065884058897323868655564888928111407673174025204934901097391698035747178088425702567338536241317416430825115842766631845543140556433048715146712624204890002370326013809980472148894341175433756155795118485809874754646053446460728847822348650642537791214695534392049615729176679108924918981291179279631225063980406655310747862618242722746646911477552333879766811994007288098945003400240128023651318148256674844786631243224166013051630865980890813074740802924005600227712310676968562831123239528230262308879400130936476971496282803995029078950677971805544841798254385015332682687651063214478841843770298389658644635687254845996370825477888738739405280367951520560579882783094289773287330888645199560761478169580213082723703347473535539119460272158700539398128541611438502230963957318241039593136493919815566809852132350748134908461246269810586756776289830148670809623665407717879234076388509331242750717213256142082870176845572018057146461952081740172673704342808643877084460390340901177106701170043280319682968999639801540445313567768242402015991535329895948451418714422949975686431291707733902208595625036763165688971394472882315957633024,10,9⟩
theorem start10 : initCheck row10 mask10 = true := by decide +kernel
theorem diag10 : (List.range 11).all (fun x => !mask10.f.testBit (256*x+16*x+x)) = true := by decide +kernel
theorem faces10 : Records (startBoard row10 mask10.m) mask10 row10 := by
  intro G h bor _
  unfold row10 at bor
  obtain ⟨l,b,r,t⟩ := bor
  have u0 := triValid h 0 11 12 (by decide) (by decide) (by decide) (l.first 0 rfl).1
  have u1 := triValid h 1 13 12 (by decide) (by decide) (by decide) (r.first 1 rfl).1
  have u2 := triValid h 2 13 14 (by decide) (by decide) (by decide) (r.last 2 rfl).1
  have u3 := triValid h 3 11 14 (by decide) (by decide) (by decide) (l.last 3 rfl).1
  have u4 := triValid h 0 4 11 (by decide) (by decide) (by decide) (nextPair l.pairs).1.1
  have u5 := triValid h 4 3 11 (by decide) (by decide) (by decide) (nextPair (nextPair l.pairs).2).1.1
  have u6 := triValid h 0 5 12 (by decide) (by decide) (by decide) (nextPair b.pairs).1.1
  have u7 := triValid h 5 1 12 (by decide) (by decide) (by decide) (nextPair (nextPair b.pairs).2).1.1
  have u8 := triValid h 1 6 13 (by decide) (by decide) (by decide) (nextPair r.pairs).1.1
  have u9 := triValid h 6 7 13 (by decide) (by decide) (by decide) (nextPair (nextPair r.pairs).2).1.1
  have u10 := triValid h 7 2 13 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair r.pairs).2).2).1.1
  have u11 := triValid h 3 9 14 (by decide) (by decide) (by decide) (nextPair t.pairs).1.1
  have u12 := triValid h 9 7 14 (by decide) (by decide) (by decide) (nextPair (nextPair t.pairs).2).1.1
  have u13 := triValid h 7 8 14 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair t.pairs).2).2).1.1
  have u14 := triValid h 8 2 14 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair (nextPair t.pairs).2).2).2).1.1
  exact (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits u0 u1) u2) u3) u4) u5) u6) u7) u8) u9) u10) u11) u12) u13) u14)
#print axioms faces10
#print axioms start10
end Square11.Geometry.Scan
namespace Square11.Geometry.Scan
open Engine
set_option exponentiation.threshold 4096
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
def row11 : Rows := ([0, 4, 3], [0, 5, 1], [1, 6, 7, 2], [3, 9, 8, 2])
def mask11 : Mask := ⟨167489583780655976944961589542960,1329574788307343454256701391557426127,128175065884058897546227129271912276801537471512028252598553255088139163680063735012906905028927851367615947353505247703344491210316272417649999231045542622473150366181070537737519642384853771311106542085253418141994464284848432225153111900518619803905234220345714917998293122476204139555646731998597994437051317118875815047998976263706706473872664793485939022085485307209301784051062096456056888868946731924392023544876639192962314269306380242975620701343675080030666587448338451255692013111158218769323977554110949256878824254834616145594599066145045598081011592724741116959629269275814011205185184161541912972177505813127205469488232780324626227076051638559777602658518324086057327108985468326465107118483846441799683381772295947284041335955284518293887789284364071723121598337257154270505795462275291215495275252540387509529103978348380227760125535668251612139228863353917457443920380435900951804886898672259236448518655909133466555367008186853544177551578894007557235009383148896010467434465093367731784032234629663722805610773674703702395511770657672926520087302289259165941454848654339766773432472197662069959631758966222995273237397504,10,10⟩
theorem start11 : initCheck row11 mask11 = true := by decide +kernel
theorem diag11 : (List.range 11).all (fun x => !mask11.f.testBit (256*x+16*x+x)) = true := by decide +kernel
theorem faces11 : Records (startBoard row11 mask11.m) mask11 row11 := by
  intro G h bor _
  unfold row11 at bor
  obtain ⟨l,b,r,t⟩ := bor
  have u0 := triValid h 0 11 12 (by decide) (by decide) (by decide) (l.first 0 rfl).1
  have u1 := triValid h 1 13 12 (by decide) (by decide) (by decide) (r.first 1 rfl).1
  have u2 := triValid h 2 13 14 (by decide) (by decide) (by decide) (r.last 2 rfl).1
  have u3 := triValid h 3 11 14 (by decide) (by decide) (by decide) (l.last 3 rfl).1
  have u4 := triValid h 0 4 11 (by decide) (by decide) (by decide) (nextPair l.pairs).1.1
  have u5 := triValid h 4 3 11 (by decide) (by decide) (by decide) (nextPair (nextPair l.pairs).2).1.1
  have u6 := triValid h 0 5 12 (by decide) (by decide) (by decide) (nextPair b.pairs).1.1
  have u7 := triValid h 5 1 12 (by decide) (by decide) (by decide) (nextPair (nextPair b.pairs).2).1.1
  have u8 := triValid h 1 6 13 (by decide) (by decide) (by decide) (nextPair r.pairs).1.1
  have u9 := triValid h 6 7 13 (by decide) (by decide) (by decide) (nextPair (nextPair r.pairs).2).1.1
  have u10 := triValid h 7 2 13 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair r.pairs).2).2).1.1
  have u11 := triValid h 3 9 14 (by decide) (by decide) (by decide) (nextPair t.pairs).1.1
  have u12 := triValid h 9 8 14 (by decide) (by decide) (by decide) (nextPair (nextPair t.pairs).2).1.1
  have u13 := triValid h 8 2 14 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair t.pairs).2).2).1.1
  exact (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits u0 u1) u2) u3) u4) u5) u6) u7) u8) u9) u10) u11) u12) u13)
#print axioms faces11
#print axioms start11
end Square11.Geometry.Scan
namespace Square11.Geometry.Scan
open Engine
set_option exponentiation.threshold 4096
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
def row17 : Rows := ([0, 4, 3], [0, 5, 1], [1, 6, 7, 8, 2], [3, 9, 7, 8, 2])
def mask17 : Mask := ⟨86200327867771026722661580603440,1329574836630828551963754238358387663,128175065884058897323868655564888928111407673174025204934901097391698035747178088425702567338536241347633448382270538847172324435440465090256467712953483856927906285914579496262284162941867728185255018749030684665661526845439158806302997255530831669316129193847782555699714332417160811483784399473410385659840176877593779041951332816422257725847399857032901370540164037987464186278869678460407574596339233785778841510006190030984556227050870725563243932783409345013912039310513841027531484639379989071597387187162685097296501982915070261397705006000021502741093786906257465107049463808872334558548065364455772614995733573395436912327270561084040228406223595367295916756469329518900643488764178269803187824928034528298736996406688823128341134377719324713716757463008887458424648504249058434721221649128147030256717347295111072704387828891079656422541029761757833642221081835590703480512782626664216923433375730531231518472539122964312049414437375435798690012598805157494065983349191328137373658776701178649867888784359954454783504308034580245608573815018096075216731213216187568306778176928563245448675564712476692791414566320131520472822054912,10,8⟩
theorem start17 : initCheck row17 mask17 = true := by decide +kernel
theorem diag17 : (List.range 11).all (fun x => !mask17.f.testBit (256*x+16*x+x)) = true := by decide +kernel
theorem faces17 : Records (startBoard row17 mask17.m) mask17 row17 := by
  intro G h bor _
  unfold row17 at bor
  obtain ⟨l,b,r,t⟩ := bor
  have u0 := triValid h 0 11 12 (by decide) (by decide) (by decide) (l.first 0 rfl).1
  have u1 := triValid h 1 13 12 (by decide) (by decide) (by decide) (r.first 1 rfl).1
  have u2 := triValid h 2 13 14 (by decide) (by decide) (by decide) (r.last 2 rfl).1
  have u3 := triValid h 3 11 14 (by decide) (by decide) (by decide) (l.last 3 rfl).1
  have u4 := triValid h 0 4 11 (by decide) (by decide) (by decide) (nextPair l.pairs).1.1
  have u5 := triValid h 4 3 11 (by decide) (by decide) (by decide) (nextPair (nextPair l.pairs).2).1.1
  have u6 := triValid h 0 5 12 (by decide) (by decide) (by decide) (nextPair b.pairs).1.1
  have u7 := triValid h 5 1 12 (by decide) (by decide) (by decide) (nextPair (nextPair b.pairs).2).1.1
  have u8 := triValid h 1 6 13 (by decide) (by decide) (by decide) (nextPair r.pairs).1.1
  have u9 := triValid h 6 7 13 (by decide) (by decide) (by decide) (nextPair (nextPair r.pairs).2).1.1
  have u10 := triValid h 7 8 13 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair r.pairs).2).2).1.1
  have u11 := triValid h 8 2 13 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair (nextPair r.pairs).2).2).2).1.1
  have u12 := triValid h 3 9 14 (by decide) (by decide) (by decide) (nextPair t.pairs).1.1
  have u13 := triValid h 9 7 14 (by decide) (by decide) (by decide) (nextPair (nextPair t.pairs).2).1.1
  have u14 := triValid h 7 8 14 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair t.pairs).2).2).1.1
  have u15 := triValid h 8 2 14 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair (nextPair t.pairs).2).2).2).1.1
  exact (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits u0 u1) u2) u3) u4) u5) u6) u7) u8) u9) u10) u11) u12) u13) u14) u15)
#print axioms faces17
#print axioms start17
end Square11.Geometry.Scan
namespace Square11.Geometry.Scan
open Engine
set_option exponentiation.threshold 4096
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
def row25 : Rows := ([0, 4, 3], [0, 5, 6, 1], [1, 6, 7, 2], [3, 9, 8, 2])
def mask25 : Mask := ⟨167489583782871820019221911306288,1329615372933648497283285889486355407,128175065884058897546227129271912276801537471512028252598553255088139163680063735012906905028927851367615947353505247703344491210316272417649999231045542622473150366181070537737519642384869421416426399365727883159919345262911000577365697596699158032185924848405946298791147777709920088730310182311932397965108678293916427293820199495966016287375606558684773946143791191537771734091629706255698935343375086679866639370609269159802377580528083931236347657724891791777058733896497152833537878123848085215315663415463095203529157087645040566875881658821775874288770218495579091552113089857116775827797082108524593746363701906894134906908048182312681391406765856487169467196469069980868893569640697195271878712987947794072799656515150768189415597958966946990845533671180810980830510080951419951895848677493166210066823030677600190437225738869619754338710008437626386698721824309204456905948281269868160769621070952611874081545609670404970060653570560215756554326691150268363121025206585755701416261688748166862665050614065874936985003288883508665348287656766931931437535768046779500432919089137180613221972115640888983146859356165316982915446341632,10,9⟩
theorem start25 : initCheck row25 mask25 = true := by decide +kernel
theorem diag25 : (List.range 11).all (fun x => !mask25.f.testBit (256*x+16*x+x)) = true := by decide +kernel
theorem faces25 : Records (startBoard row25 mask25.m) mask25 row25 := by
  intro G h bor _
  unfold row25 at bor
  obtain ⟨l,b,r,t⟩ := bor
  have u0 := triValid h 0 11 12 (by decide) (by decide) (by decide) (l.first 0 rfl).1
  have u1 := triValid h 1 13 12 (by decide) (by decide) (by decide) (r.first 1 rfl).1
  have u2 := triValid h 2 13 14 (by decide) (by decide) (by decide) (r.last 2 rfl).1
  have u3 := triValid h 3 11 14 (by decide) (by decide) (by decide) (l.last 3 rfl).1
  have u4 := triValid h 0 4 11 (by decide) (by decide) (by decide) (nextPair l.pairs).1.1
  have u5 := triValid h 4 3 11 (by decide) (by decide) (by decide) (nextPair (nextPair l.pairs).2).1.1
  have u6 := triValid h 0 5 12 (by decide) (by decide) (by decide) (nextPair b.pairs).1.1
  have u7 := triValid h 5 6 12 (by decide) (by decide) (by decide) (nextPair (nextPair b.pairs).2).1.1
  have u8 := triValid h 6 1 12 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair b.pairs).2).2).1.1
  have u9 := triValid h 1 6 13 (by decide) (by decide) (by decide) (nextPair r.pairs).1.1
  have u10 := triValid h 6 7 13 (by decide) (by decide) (by decide) (nextPair (nextPair r.pairs).2).1.1
  have u11 := triValid h 7 2 13 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair r.pairs).2).2).1.1
  have u12 := triValid h 3 9 14 (by decide) (by decide) (by decide) (nextPair t.pairs).1.1
  have u13 := triValid h 9 8 14 (by decide) (by decide) (by decide) (nextPair (nextPair t.pairs).2).1.1
  have u14 := triValid h 8 2 14 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair t.pairs).2).2).1.1
  exact (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits u0 u1) u2) u3) u4) u5) u6) u7) u8) u9) u10) u11) u12) u13) u14)
#print axioms faces25
#print axioms start25
end Square11.Geometry.Scan
namespace Square11.Geometry.Scan
open Engine
set_option exponentiation.threshold 4096
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
def row27 : Rows := ([0, 4, 3], [0, 5, 6, 1], [1, 6, 7, 8, 2], [3, 9, 8, 2])
def mask27 : Mask := ⟨167527998005252984668561176789040,1329615381599228772285453613504592847,128175065884058897546227129271912276801537471512028252598553255088139163680063735012906905028927851397832964910659943783884970102616181074857751797286402274511054281769636224019331656432395974167925262319640082015706117462296712922939847029881339058964262827558194462441246380950401791289175600494163503993723791191103551025023669694145551266576094938165341436917143235517947821425495984475978486288396172208970636093984215966620920755948088675908778515767498212785370545494700316892506531639988546056650741723225649364348687574277306833244507714143825571485022207147451541326479866014925895907503303702681976702714799793034725822864493265507982880407709083902944823373055616405479763771073986819875505776437812742158453929218492117782217612876414113004022893005648087000752927621243160145577477190127393424756730525840360515006705106514429600174494261909554071670133282479387442507226987508023046450303729469886963517147971947797264052921545983569815071665585612617213309924095386742937612813764279302232213256429426189590228062283350320668554845480249698110705815562548544118764010834774036124768439084728328912772584951090975621072310763520,10,8⟩
theorem start27 : initCheck row27 mask27 = true := by decide +kernel
theorem diag27 : (List.range 11).all (fun x => !mask27.f.testBit (256*x+16*x+x)) = true := by decide +kernel
theorem faces27 : Records (startBoard row27 mask27.m) mask27 row27 := by
  intro G h bor _
  unfold row27 at bor
  obtain ⟨l,b,r,t⟩ := bor
  have u0 := triValid h 0 11 12 (by decide) (by decide) (by decide) (l.first 0 rfl).1
  have u1 := triValid h 1 13 12 (by decide) (by decide) (by decide) (r.first 1 rfl).1
  have u2 := triValid h 2 13 14 (by decide) (by decide) (by decide) (r.last 2 rfl).1
  have u3 := triValid h 3 11 14 (by decide) (by decide) (by decide) (l.last 3 rfl).1
  have u4 := triValid h 0 4 11 (by decide) (by decide) (by decide) (nextPair l.pairs).1.1
  have u5 := triValid h 4 3 11 (by decide) (by decide) (by decide) (nextPair (nextPair l.pairs).2).1.1
  have u6 := triValid h 0 5 12 (by decide) (by decide) (by decide) (nextPair b.pairs).1.1
  have u7 := triValid h 5 6 12 (by decide) (by decide) (by decide) (nextPair (nextPair b.pairs).2).1.1
  have u8 := triValid h 6 1 12 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair b.pairs).2).2).1.1
  have u9 := triValid h 1 6 13 (by decide) (by decide) (by decide) (nextPair r.pairs).1.1
  have u10 := triValid h 6 7 13 (by decide) (by decide) (by decide) (nextPair (nextPair r.pairs).2).1.1
  have u11 := triValid h 7 8 13 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair r.pairs).2).2).1.1
  have u12 := triValid h 8 2 13 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair (nextPair r.pairs).2).2).2).1.1
  have u13 := triValid h 3 9 14 (by decide) (by decide) (by decide) (nextPair t.pairs).1.1
  have u14 := triValid h 9 8 14 (by decide) (by decide) (by decide) (nextPair (nextPair t.pairs).2).1.1
  have u15 := triValid h 8 2 14 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair t.pairs).2).2).1.1
  exact (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits u0 u1) u2) u3) u4) u5) u6) u7) u8) u9) u10) u11) u12) u13) u14) u15)
#print axioms faces27
#print axioms start27
end Square11.Geometry.Scan
namespace Square11.Geometry.Scan
open Engine
set_option exponentiation.threshold 4096
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
def row29 : Rows := ([0, 4, 3], [0, 5, 6, 1], [1, 7, 2], [3, 9, 8, 2])
def mask29 : Mask := ⟨167489574404399558992696193712176,1329615372933647095329610387653458831,128175065884058897546227129271912276801537471512028252598553255088139163680063735012906905028927851367615730787309196215970340836285070553828138521733923634179786026465314246410634399712120306846890088596864560580428306079405131308759197762627461276646623626737582721683955266826612159851615768120384328656550053034207348160026385007742360794674814646450222497553499096438799436549160960018635528962075084707361506176551105658607514912858268259165489256471608015277582743461146807701949351899386660379613717150835449282175344059624462100141049679196530083973065696987147513784105971856260850620835126049603637845994824809905219056992980003064423543159182680989184580542003292340482831912485958632276583881432918777990871702902555621864075917191562171518438885326732174610872978628429800390357857556107069068397496413500388187808910755440073884549270073074203705685134363485670220299190419159688784799229007429802727650968724039387088482807494383735062928645906249025519264319027760121707025334311742185962568780647511232210760672078899586442772853846006472285735086238510401570597732387381556860237824944881805129162556163237917173569585938432,10,10⟩
theorem start29 : initCheck row29 mask29 = true := by decide +kernel
theorem diag29 : (List.range 11).all (fun x => !mask29.f.testBit (256*x+16*x+x)) = true := by decide +kernel
theorem faces29 : Records (startBoard row29 mask29.m) mask29 row29 := by
  intro G h bor _
  unfold row29 at bor
  obtain ⟨l,b,r,t⟩ := bor
  have u0 := triValid h 0 11 12 (by decide) (by decide) (by decide) (l.first 0 rfl).1
  have u1 := triValid h 1 13 12 (by decide) (by decide) (by decide) (r.first 1 rfl).1
  have u2 := triValid h 2 13 14 (by decide) (by decide) (by decide) (r.last 2 rfl).1
  have u3 := triValid h 3 11 14 (by decide) (by decide) (by decide) (l.last 3 rfl).1
  have u4 := triValid h 0 4 11 (by decide) (by decide) (by decide) (nextPair l.pairs).1.1
  have u5 := triValid h 4 3 11 (by decide) (by decide) (by decide) (nextPair (nextPair l.pairs).2).1.1
  have u6 := triValid h 0 5 12 (by decide) (by decide) (by decide) (nextPair b.pairs).1.1
  have u7 := triValid h 5 6 12 (by decide) (by decide) (by decide) (nextPair (nextPair b.pairs).2).1.1
  have u8 := triValid h 6 1 12 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair b.pairs).2).2).1.1
  have u9 := triValid h 1 7 13 (by decide) (by decide) (by decide) (nextPair r.pairs).1.1
  have u10 := triValid h 7 2 13 (by decide) (by decide) (by decide) (nextPair (nextPair r.pairs).2).1.1
  have u11 := triValid h 3 9 14 (by decide) (by decide) (by decide) (nextPair t.pairs).1.1
  have u12 := triValid h 9 8 14 (by decide) (by decide) (by decide) (nextPair (nextPair t.pairs).2).1.1
  have u13 := triValid h 8 2 14 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair t.pairs).2).2).1.1
  exact (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits u0 u1) u2) u3) u4) u5) u6) u7) u8) u9) u10) u11) u12) u13)
#print axioms faces29
#print axioms start29
end Square11.Geometry.Scan
namespace Square11.Geometry.Scan
open Engine
set_option exponentiation.threshold 4096
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
def row36 : Rows := ([0, 5, 4, 3], [0, 5, 6, 1], [1, 7, 8, 2], [3, 9, 8, 2])
def mask36 : Mask := ⟨167527988626781264619348511031296,1329615381604063078330009037854866351,128175065884058897546227129271912276801537471512028252598553255088139163680063735012906905028927851397832748344463892296510819728584979211035891087974783286217689942053879932692446413759646859598388951550776759436215078278790843654333347195809642303424961605889830885335085035742808490485551232853378743622441098961957437349535001276578189528620545212049028536399025523945216249462439206618484741092738469240007295085998100978219232057575794998872035076352410476255680839226227414636904364885206092060678148237557940622908130228685718633810494794279185936488894098430418122825283611551080365207646377574001396243135318703130672827609058445208033179621139799954207772529048376468480482293357526235064236071400216009236315334996142115039260681930793512968092788251146517228581678487869181776760213101666474544709281094366320111617907759471708107321870835646569546428826777083920381098828742943328641665161644132855778443045367726336734204053134317424461678837285171772515968304889387237685378186250192230056401977999027653859499951078170262182386225879692769772751265186664652138987999327554363550992890520288014245728999009330296399984280469504,10,8⟩
theorem start36 : initCheck row36 mask36 = true := by decide +kernel
theorem diag36 : (List.range 11).all (fun x => !mask36.f.testBit (256*x+16*x+x)) = true := by decide +kernel
theorem faces36 : Records (startBoard row36 mask36.m) mask36 row36 := by
  intro G h bor _
  unfold row36 at bor
  obtain ⟨l,b,r,t⟩ := bor
  have u0 := triValid h 0 11 12 (by decide) (by decide) (by decide) (l.first 0 rfl).1
  have u1 := triValid h 1 13 12 (by decide) (by decide) (by decide) (r.first 1 rfl).1
  have u2 := triValid h 2 13 14 (by decide) (by decide) (by decide) (r.last 2 rfl).1
  have u3 := triValid h 3 11 14 (by decide) (by decide) (by decide) (l.last 3 rfl).1
  have u4 := triValid h 0 5 11 (by decide) (by decide) (by decide) (nextPair l.pairs).1.1
  have u5 := triValid h 5 4 11 (by decide) (by decide) (by decide) (nextPair (nextPair l.pairs).2).1.1
  have u6 := triValid h 4 3 11 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair l.pairs).2).2).1.1
  have u7 := triValid h 0 5 12 (by decide) (by decide) (by decide) (nextPair b.pairs).1.1
  have u8 := triValid h 5 6 12 (by decide) (by decide) (by decide) (nextPair (nextPair b.pairs).2).1.1
  have u9 := triValid h 6 1 12 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair b.pairs).2).2).1.1
  have u10 := triValid h 1 7 13 (by decide) (by decide) (by decide) (nextPair r.pairs).1.1
  have u11 := triValid h 7 8 13 (by decide) (by decide) (by decide) (nextPair (nextPair r.pairs).2).1.1
  have u12 := triValid h 8 2 13 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair r.pairs).2).2).1.1
  have u13 := triValid h 3 9 14 (by decide) (by decide) (by decide) (nextPair t.pairs).1.1
  have u14 := triValid h 9 8 14 (by decide) (by decide) (by decide) (nextPair (nextPair t.pairs).2).1.1
  have u15 := triValid h 8 2 14 (by decide) (by decide) (by decide) (nextPair (nextPair (nextPair t.pairs).2).2).1.1
  exact (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits (unionBits u0 u1) u2) u3) u4) u5) u6) u7) u8) u9) u10) u11) u12) u13) u14) u15)
#print axioms faces36
#print axioms start36
end Square11.Geometry.Scan
