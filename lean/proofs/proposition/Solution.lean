import Mathlib
import Target

private def checkPow2_2958 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => checkPow2_2958 f d lo && checkPow2_2958 f d (lo + 2 ^ d)

private lemma checkPow2_2958_spec (f : ℕ → Bool) :
    ∀ (d lo k : ℕ), checkPow2_2958 f d lo = true → lo ≤ k → k < lo + 2 ^ d → f k = true
  | 0, lo, k, hchk, hlo, hhi => by
    have hk : k = lo := by omega
    subst hk
    exact hchk
  | d + 1, lo, k, hchk, hlo, hhi => by
    simp only [checkPow2_2958, Bool.and_eq_true] at hchk
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hlt : k < lo + 2 ^ d
    · exact checkPow2_2958_spec f d lo k hchk.1 hlo hlt
    · exact checkPow2_2958_spec f d (lo + 2 ^ d) k hchk.2 (by omega) (by omega)

private lemma forall_fin153_of_check (P : Fin 153 → Prop) [DecidablePred P]
    (h : checkPow2_2958 (fun k => if hk : k < 153 then decide (P ⟨k, hk⟩) else true) 8 0 = true) :
    ∀ u : Fin 153, P u := by
  intro u
  have h1 := checkPow2_2958_spec _ 8 0 u.val h (Nat.zero_le _) (by omega)
  simp only [u.isLt, ↓reduceDIte, decide_eq_true_eq] at h1
  exact h1

private def sumPow2_2958 (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, lo => f lo
  | d + 1, lo => sumPow2_2958 f d lo + sumPow2_2958 f d (lo + 2 ^ d)

private lemma sumPow2_2958_eq_Ico (f : ℕ → ℤ) :
    ∀ (d lo : ℕ), sumPow2_2958 f d lo = (Finset.Ico lo (lo + 2 ^ d)).sum f
  | 0, lo => by
    simp [sumPow2_2958, Nat.Ico_succ_singleton]
  | d + 1, lo => by
    simp only [sumPow2_2958]
    rw [sumPow2_2958_eq_Ico f d lo, sumPow2_2958_eq_Ico f d (lo + 2 ^ d)]
    have hpow : lo + 2 ^ d + 2 ^ d = lo + 2 ^ (d + 1) := by ring
    have hle1 : lo ≤ lo + 2 ^ d := Nat.le_add_right _ _
    have hle2 : lo + 2 ^ d ≤ lo + 2 ^ (d + 1) := by rw [← hpow]; exact Nat.le_add_right _ _
    rw [hpow, Finset.sum_Ico_consecutive f hle1 hle2]

private lemma fin153_sum_eq_sumPow2 (f : Fin 153 → ℤ) :
    (Finset.univ.sum f) = sumPow2_2958 (fun k => if hk : k < 153 then f ⟨k, hk⟩ else 0) 8 0 := by
  rw [sumPow2_2958_eq_Ico, zero_add]
  have hsplit : (Finset.Ico 0 (2 ^ 8)).sum (fun k => if hk : k < 153 then f ⟨k, hk⟩ else 0) =
      (Finset.Ico 0 153).sum (fun k => if hk : k < 153 then f ⟨k, hk⟩ else 0) := by
    rw [← Finset.sum_Ico_consecutive (fun k => if hk : k < 153 then f ⟨k, hk⟩ else 0)
      (by norm_num : 0 ≤ 153) (by norm_num : 153 ≤ 2 ^ 8)]
    have hzero : (Finset.Ico 153 (2 ^ 8)).sum (fun k => if hk : k < 153 then f ⟨k, hk⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      have hnot : ¬ k < 153 := by omega
      simp [hnot]
    rw [hzero, add_zero]
  rw [hsplit]
  symm
  refine Finset.sum_nbij (fun k => if hk : k < 153 then ⟨k, hk⟩ else ⟨0, by decide⟩) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_univ _
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
    simp only [ha.2, hb.2, ↓reduceDIte, Fin.mk.injEq] at hab
    exact hab
  · intro u _
    refine ⟨u.val, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨Nat.zero_le _, u.isLt⟩), ?_⟩
    simp [u.isLt]
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    simp [hk.2]

private def adjMask2958 (u : Fin 153) : Nat :=
  (if u.val < 76 then (if u.val < 38 then (if u.val < 19 then (if u.val < 9 then (if u.val < 4 then (if u.val < 2 then (if u.val < 1 then 356942772562125744368653088482702539249418240 else 5904122376394740699533224229547402953721643008) else (if u.val < 3 then 100702502087685293878980512990521688569413632 else 3568587545726669211183365212402830508302663680)) else (if u.val < 6 then (if u.val < 5 then 6070005864482314751358720548708344832610009088 else 2509530754888339696753486516268093706421141504) else (if u.val < 7 then 44655936906294750708576412217167493446762496 else (if u.val < 8 then 1031583733203815357452290329556593112505122816 else 25099567674913310062694928977424443033255936)))) else (if u.val < 14 then (if u.val < 11 then (if u.val < 10 then 2918675372711211133268289502487645929421144064 else 2788274629079344648603761403181624140890112) else (if u.val < 12 then 557737772160642652860004788128235586581692416 else (if u.val < 13 then 1605830946724614149211224909971479991051878400 else 1396566852209967471029116112520051991511040))) else (if u.val < 16 then (if u.val < 15 then 758581952712842878205802389481249290871373824 else 190754874746758822302338376442150079430656) else (if u.val < 17 then 6646407236955407861734700308565422378057728 else (if u.val < 18 then 124222481335602968214156494798945611587520136 else 1694867530877381075077580703770872611455631377))))) else (if u.val < 28 then (if u.val < 23 then (if u.val < 21 then (if u.val < 20 then 903269421045388307044635411929602198224241408 else 8576738209020561916531704965713237415259277440) else (if u.val < 22 then 45995981557368272807030420994940625611673609 else 3055204942064491901910582184235592768706101392)) else (if u.val < 25 then (if u.val < 24 then 3484832384261687780862677172243918112170048 else 5090150706224358614885246784152694350537564186) else (if u.val < 26 then 357552381947924112281569898796665730389512194 else (if u.val < 27 then 5980781105641392856171784854525328580438667808 else 87346599037257688339214362248036170600532)))) else (if u.val < 33 then (if u.val < 30 then (if u.val < 29 then 1792422491040210021829325217937862173808149504 else 1433042021023183163043762213793736694863790088) else (if u.val < 31 then 44782563156787496690808697890075477803008036 else (if u.val < 32 then 2866168432059095480536393038410158083344966020 else 2809421732287725414295416812836937317501444))) else (if u.val < 35 then (if u.val < 34 then 1299064688963037936937553293393135913472622856 else 2141570172321266182195295602234804585420062868) else (if u.val < 36 then 4460247402749538833304017425972142073737907460 else (if u.val < 37 then 5955006904972953594008895478989004698829193729 else 44689464773670208340146306887852953988768544)))))) else (if u.val < 57 then (if u.val < 47 then (if u.val < 42 then (if u.val < 40 then (if u.val < 39 then 7493240945330252225151014693317241666164293636 else 22344471493348518652146994708437344272257040) else (if u.val < 41 then 9366683210971929753640531685164559521975402560 else 25089454993812957875495665903358922006478976)) else (if u.val < 44 then (if u.val < 43 then 2185473715338955129709358534055417015324119425 else 30048694895612103904956863996343326607392) else (if u.val < 45 then 89213871825004112196202870170982769317958144 else (if u.val < 46 then 97565806434894011157623106863561769829368864 else 5929082656724817013437207178320754470560768)))) else (if u.val < 52 then (if u.val < 49 then (if u.val < 48 then 1401282953174511787970737152670915801649252 else 4373908581127442338411563628506917245220315136) else (if u.val < 50 then 2876842834396870188774476879436512153496552960 else (if u.val < 51 then 7136981685636236203729946843071185822102882304 else 1807076517228829786435140004141988090556194953))) else (if u.val < 54 then (if u.val < 53 then 109083427781167298334910103913670509603330 else 6620661363971162980161646507219147987533827) else (if u.val < 55 then 359621299839331558636525397727777911459545248 else (if u.val < 56 then 9289654256846490890355833959779992085087715617 else 356953507476379757347580073035396257320800808))))) else (if u.val < 66 then (if u.val < 61 then (if u.val < 59 then (if u.val < 58 then 2854583859502361571286693750137406885080375344 else 1929443908813931506076728106411013475140160) else (if u.val < 60 then 714321255728603485449349665304289579519508554 else 802833207774459668661742104387920234706833408)) else (if u.val < 63 then (if u.val < 62 then 45037094403601195584190760576937157410161666 else 6428280320083422316047501999482157355470196736) else (if u.val < 64 then 6068818973018092919775105549602640122079281280 else (if u.val < 65 then 25268738575786456158500176713783265131069697 else 380356743366942076406101952062901085514285600)))) else (if u.val < 71 then (if u.val < 68 then (if u.val < 67 then 1418722258285134295767030026909076028655680 else 122670446112829466688507788078212505936396400) else (if u.val < 69 then 1395178987602474554652349103337829386178820 else (if u.val < 70 then 8786504503908811158321007479556987726642413573 else 3488639376510909911496247126707836315256850))) else (if u.val < 73 then (if u.val < 72 then 5708990946326799659142750565511173106135272452 else 62116600091794697412965232477664911787295760) else (if u.val < 74 then 2876861634971301613840743981783583709155688482 else (if u.val < 75 then 11155817165175014201632681213380393204721952 else 2943960086920071246438219400691358226966448131))))))) else (if u.val < 114 then (if u.val < 95 then (if u.val < 85 then (if u.val < 80 then (if u.val < 78 then (if u.val < 77 then 9061081650896923772193266773505482034401793 else 362830167751689063064117315677236360403685664) else (if u.val < 79 then 397406928988030693780296995376215570482544640 else 46223956722564054586883179522367609152471052)) else (if u.val < 82 then (if u.val < 81 then 1249887934592499642874225301179866080505627138 else 44604220633273682064648763960096846103708704) else (if u.val < 83 then 7136937066243298183038042473682257135316508673 else (if u.val < 84 then 22483328080647081322293734254661655471592520 else 23140862488233694995853293010620829532553)))) else (if u.val < 90 then (if u.val < 87 then (if u.val < 86 then 290269025844416957333223343197998903394839048 else 178754414065429157288329263973755541931426112) else (if u.val < 88 then 6428239059380217707604633672896507358667475332 else (if u.val < 89 then 111509234313590610585254441318947252862981120 else 100788914834729273330876800273792105057504768))) else (if u.val < 92 then (if u.val < 91 then 674684655881420535251253069863876762573881366 else 53661168158313978566481440532421242055565316) else (if u.val < 93 then 4315304458041576760393826078001158669606338624 else (if u.val < 94 then 176267224067901887571987340433633390370954 else 22345078940525609850144538625571317543371905))))) else (if u.val < 104 then (if u.val < 99 then (if u.val < 97 then (if u.val < 96 then 362934304790105213862193299184233487231090946 else 1394221930464231219865352954315042297218124) else (if u.val < 98 then 1438398921330676613400942461453333567417352216 else 2946867091557546083356593052460375885629358113)) else (if u.val < 101 then (if u.val < 100 then 1070792385492839664324139898824140752376823938 else 903180186522016337155079385129119285203961872) else (if u.val < 102 then 2230074865618819256162245904038037977182267394 else (if u.val < 103 then 111503738465199366740151437585535959646613504 else 6245602454824534805858574758872735452172946944)))) else (if u.val < 109 then (if u.val < 106 then (if u.val < 105 then 5662533883583089944306004965760683000202496 else 359697858265249600774443958315305599198364160) else (if u.val < 107 then 107499283266179085871713049335150924035014664 else (if u.val < 108 then 178516214430965966230269903394727286958751748 else 6435857045767957846978856607845911880846545480))) else (if u.val < 111 then (if u.val < 110 then 2866168432391556985898865147728551047147569408 else 4460150570976856942401715199075497241271599218) else (if u.val < 112 then 3568164191738823433699521048186755454119215106 else (if u.val < 113 then 1070436243067108327561455908290487642685964816 else 1471849864997028601275968278043891288393203715)))))) else (if u.val < 133 then (if u.val < 123 then (if u.val < 118 then (if u.val < 116 then (if u.val < 115 then 89233278552464700937621464691753509831313416 else 740540830247937836758113649782455193982980) else (if u.val < 117 then 1428641843187823205902105788856825684559465536 else 3099803582639974804910654286600899579941487617)) else (if u.val < 120 then (if u.val < 119 then 5904122461540481966245913412019488755009191976 else 7136260241601364742729188109863648230214239368) else (if u.val < 121 then 8566279236480443028042096402719787251759645762 else (if u.val < 122 then 2854556721394321509823717731626016395887657044 else 87452615031096245255249292829380313522176)))) else (if u.val < 128 then (if u.val < 125 then (if u.val < 124 then 715584383230769210291555618928458034391810564 else 44645812176682464317943771674242814757208624) else (if u.val < 126 then 7493050388038113519847680451960878216029151632 else (if u.val < 127 then 1694878437133943305859461091034939740258304075 else 1393796576206436397063120042739659726487681))) else (if u.val < 130 then (if u.val < 129 then 5709344664568719493548900554981077766942101765 else 5712834623047839610906339447165079366117360836) else (if u.val < 131 then 43558803207375068898240909782117641160962 else (if u.val < 132 then 2885595168556089831700923067394751960522752 else 341611595075658609143459271154937675793))))) else (if u.val < 143 then (if u.val < 138 then (if u.val < 135 then (if u.val < 134 then 2142268741780952822389388808308777871973056768 else 44601491061918994782045127177542775569842192) else (if u.val < 136 then 11498843137861699510496519298024104081752129 else (if u.val < 137 then 34151083944133609645292910519819940296921099 else 697085044727847222894705261044160291543040))) else (if u.val < 140 then (if u.val < 139 then 43896425496071195240939294477585722966024 else 2899359063580872243662535092555913281063190624) else (if u.val < 141 then 170224676395744081393277836777408831664 else (if u.val < 142 then 189559079053706506588461539422662984835531024 else 22324054883457715851585541868718756770873984)))) else (if u.val < 148 then (if u.val < 145 then (if u.val < 144 then 2831149376955638951941631045923384021090310 else 5714674890265413014780012978070272148639000832) else (if u.val < 146 then 21799515993486844350417233681099203281088 else (if u.val < 147 then 358227588231161581644713027064656061962126484 else 2787614958933698920914344218420329145176192))) else (if u.val < 150 then (if u.val < 149 then 90602285689886427463985231524082767305508865 else 46007547778792253311250580703903029863661600) else (if u.val < 151 then 2850622921280387976012186315797857046880 else (if u.val < 152 then 45298392673518075803729435909247104700130824 else 22301766731354301799129977561710565476278354))))))))

private def arc2958 (u v : Fin 153) : Prop :=
  (adjMask2958 u).testBit v.val = true

private instance : DecidableRel arc2958 := fun u v =>
  inferInstanceAs (Decidable ((adjMask2958 u).testBit v.val = true))

private def gT_fun (u : Fin 153) : Fin 153 :=
  (if u.val < 76 then (if u.val < 38 then (if u.val < 19 then (if u.val < 9 then (if u.val < 4 then (if u.val < 2 then (if u.val < 1 then ⟨32, by decide⟩ else ⟨18, by decide⟩) else (if u.val < 3 then ⟨19, by decide⟩ else ⟨20, by decide⟩)) else (if u.val < 6 then (if u.val < 5 then ⟨21, by decide⟩ else ⟨22, by decide⟩) else (if u.val < 7 then ⟨23, by decide⟩ else (if u.val < 8 then ⟨24, by decide⟩ else ⟨25, by decide⟩)))) else (if u.val < 14 then (if u.val < 11 then (if u.val < 10 then ⟨26, by decide⟩ else ⟨27, by decide⟩) else (if u.val < 12 then ⟨28, by decide⟩ else (if u.val < 13 then ⟨29, by decide⟩ else ⟨30, by decide⟩))) else (if u.val < 16 then (if u.val < 15 then ⟨31, by decide⟩ else ⟨16, by decide⟩) else (if u.val < 17 then ⟨17, by decide⟩ else (if u.val < 18 then ⟨33, by decide⟩ else ⟨34, by decide⟩))))) else (if u.val < 28 then (if u.val < 23 then (if u.val < 21 then (if u.val < 20 then ⟨35, by decide⟩ else ⟨36, by decide⟩) else (if u.val < 22 then ⟨37, by decide⟩ else ⟨38, by decide⟩)) else (if u.val < 25 then (if u.val < 24 then ⟨39, by decide⟩ else ⟨40, by decide⟩) else (if u.val < 26 then ⟨41, by decide⟩ else (if u.val < 27 then ⟨42, by decide⟩ else ⟨43, by decide⟩)))) else (if u.val < 33 then (if u.val < 30 then (if u.val < 29 then ⟨44, by decide⟩ else ⟨45, by decide⟩) else (if u.val < 31 then ⟨46, by decide⟩ else (if u.val < 32 then ⟨1, by decide⟩ else ⟨47, by decide⟩))) else (if u.val < 35 then (if u.val < 34 then ⟨48, by decide⟩ else ⟨49, by decide⟩) else (if u.val < 36 then ⟨50, by decide⟩ else (if u.val < 37 then ⟨51, by decide⟩ else ⟨52, by decide⟩)))))) else (if u.val < 57 then (if u.val < 47 then (if u.val < 42 then (if u.val < 40 then (if u.val < 39 then ⟨53, by decide⟩ else ⟨54, by decide⟩) else (if u.val < 41 then ⟨55, by decide⟩ else ⟨56, by decide⟩)) else (if u.val < 44 then (if u.val < 43 then ⟨57, by decide⟩ else ⟨58, by decide⟩) else (if u.val < 45 then ⟨59, by decide⟩ else (if u.val < 46 then ⟨60, by decide⟩ else ⟨2, by decide⟩)))) else (if u.val < 52 then (if u.val < 49 then (if u.val < 48 then ⟨61, by decide⟩ else ⟨62, by decide⟩) else (if u.val < 50 then ⟨63, by decide⟩ else (if u.val < 51 then ⟨64, by decide⟩ else ⟨65, by decide⟩))) else (if u.val < 54 then (if u.val < 53 then ⟨66, by decide⟩ else ⟨67, by decide⟩) else (if u.val < 55 then ⟨68, by decide⟩ else (if u.val < 56 then ⟨69, by decide⟩ else ⟨70, by decide⟩))))) else (if u.val < 66 then (if u.val < 61 then (if u.val < 59 then (if u.val < 58 then ⟨71, by decide⟩ else ⟨72, by decide⟩) else (if u.val < 60 then ⟨73, by decide⟩ else ⟨3, by decide⟩)) else (if u.val < 63 then (if u.val < 62 then ⟨74, by decide⟩ else ⟨75, by decide⟩) else (if u.val < 64 then ⟨76, by decide⟩ else (if u.val < 65 then ⟨77, by decide⟩ else ⟨78, by decide⟩)))) else (if u.val < 71 then (if u.val < 68 then (if u.val < 67 then ⟨79, by decide⟩ else ⟨80, by decide⟩) else (if u.val < 69 then ⟨81, by decide⟩ else (if u.val < 70 then ⟨82, by decide⟩ else ⟨83, by decide⟩))) else (if u.val < 73 then (if u.val < 72 then ⟨84, by decide⟩ else ⟨85, by decide⟩) else (if u.val < 74 then ⟨4, by decide⟩ else (if u.val < 75 then ⟨86, by decide⟩ else ⟨87, by decide⟩))))))) else (if u.val < 114 then (if u.val < 95 then (if u.val < 85 then (if u.val < 80 then (if u.val < 78 then (if u.val < 77 then ⟨88, by decide⟩ else ⟨89, by decide⟩) else (if u.val < 79 then ⟨90, by decide⟩ else ⟨91, by decide⟩)) else (if u.val < 82 then (if u.val < 81 then ⟨92, by decide⟩ else ⟨93, by decide⟩) else (if u.val < 83 then ⟨94, by decide⟩ else (if u.val < 84 then ⟨95, by decide⟩ else ⟨96, by decide⟩)))) else (if u.val < 90 then (if u.val < 87 then (if u.val < 86 then ⟨5, by decide⟩ else ⟨97, by decide⟩) else (if u.val < 88 then ⟨98, by decide⟩ else (if u.val < 89 then ⟨99, by decide⟩ else ⟨100, by decide⟩))) else (if u.val < 92 then (if u.val < 91 then ⟨101, by decide⟩ else ⟨102, by decide⟩) else (if u.val < 93 then ⟨103, by decide⟩ else (if u.val < 94 then ⟨104, by decide⟩ else ⟨105, by decide⟩))))) else (if u.val < 104 then (if u.val < 99 then (if u.val < 97 then (if u.val < 96 then ⟨106, by decide⟩ else ⟨6, by decide⟩) else (if u.val < 98 then ⟨107, by decide⟩ else ⟨108, by decide⟩)) else (if u.val < 101 then (if u.val < 100 then ⟨109, by decide⟩ else ⟨110, by decide⟩) else (if u.val < 102 then ⟨111, by decide⟩ else (if u.val < 103 then ⟨112, by decide⟩ else ⟨113, by decide⟩)))) else (if u.val < 109 then (if u.val < 106 then (if u.val < 105 then ⟨114, by decide⟩ else ⟨115, by decide⟩) else (if u.val < 107 then ⟨7, by decide⟩ else (if u.val < 108 then ⟨116, by decide⟩ else ⟨117, by decide⟩))) else (if u.val < 111 then (if u.val < 110 then ⟨118, by decide⟩ else ⟨119, by decide⟩) else (if u.val < 112 then ⟨120, by decide⟩ else (if u.val < 113 then ⟨121, by decide⟩ else ⟨122, by decide⟩)))))) else (if u.val < 133 then (if u.val < 123 then (if u.val < 118 then (if u.val < 116 then (if u.val < 115 then ⟨123, by decide⟩ else ⟨8, by decide⟩) else (if u.val < 117 then ⟨124, by decide⟩ else ⟨125, by decide⟩)) else (if u.val < 120 then (if u.val < 119 then ⟨126, by decide⟩ else ⟨127, by decide⟩) else (if u.val < 121 then ⟨128, by decide⟩ else (if u.val < 122 then ⟨129, by decide⟩ else ⟨130, by decide⟩)))) else (if u.val < 128 then (if u.val < 125 then (if u.val < 124 then ⟨9, by decide⟩ else ⟨131, by decide⟩) else (if u.val < 126 then ⟨132, by decide⟩ else (if u.val < 127 then ⟨133, by decide⟩ else ⟨134, by decide⟩))) else (if u.val < 130 then (if u.val < 129 then ⟨135, by decide⟩ else ⟨136, by decide⟩) else (if u.val < 131 then ⟨10, by decide⟩ else (if u.val < 132 then ⟨137, by decide⟩ else ⟨138, by decide⟩))))) else (if u.val < 143 then (if u.val < 138 then (if u.val < 135 then (if u.val < 134 then ⟨139, by decide⟩ else ⟨140, by decide⟩) else (if u.val < 136 then ⟨141, by decide⟩ else (if u.val < 137 then ⟨11, by decide⟩ else ⟨142, by decide⟩))) else (if u.val < 140 then (if u.val < 139 then ⟨143, by decide⟩ else ⟨144, by decide⟩) else (if u.val < 141 then ⟨145, by decide⟩ else (if u.val < 142 then ⟨12, by decide⟩ else ⟨146, by decide⟩)))) else (if u.val < 148 then (if u.val < 145 then (if u.val < 144 then ⟨147, by decide⟩ else ⟨148, by decide⟩) else (if u.val < 146 then ⟨13, by decide⟩ else (if u.val < 147 then ⟨149, by decide⟩ else ⟨150, by decide⟩))) else (if u.val < 150 then (if u.val < 149 then ⟨14, by decide⟩ else ⟨151, by decide⟩) else (if u.val < 151 then ⟨15, by decide⟩ else (if u.val < 152 then ⟨152, by decide⟩ else ⟨0, by decide⟩))))))))

private def gT_inv (u : Fin 153) : Fin 153 :=
  (if u.val < 76 then (if u.val < 38 then (if u.val < 19 then (if u.val < 9 then (if u.val < 4 then (if u.val < 2 then (if u.val < 1 then ⟨152, by decide⟩ else ⟨31, by decide⟩) else (if u.val < 3 then ⟨46, by decide⟩ else ⟨60, by decide⟩)) else (if u.val < 6 then (if u.val < 5 then ⟨73, by decide⟩ else ⟨85, by decide⟩) else (if u.val < 7 then ⟨96, by decide⟩ else (if u.val < 8 then ⟨106, by decide⟩ else ⟨115, by decide⟩)))) else (if u.val < 14 then (if u.val < 11 then (if u.val < 10 then ⟨123, by decide⟩ else ⟨130, by decide⟩) else (if u.val < 12 then ⟨136, by decide⟩ else (if u.val < 13 then ⟨141, by decide⟩ else ⟨145, by decide⟩))) else (if u.val < 16 then (if u.val < 15 then ⟨148, by decide⟩ else ⟨150, by decide⟩) else (if u.val < 17 then ⟨15, by decide⟩ else (if u.val < 18 then ⟨16, by decide⟩ else ⟨1, by decide⟩))))) else (if u.val < 28 then (if u.val < 23 then (if u.val < 21 then (if u.val < 20 then ⟨2, by decide⟩ else ⟨3, by decide⟩) else (if u.val < 22 then ⟨4, by decide⟩ else ⟨5, by decide⟩)) else (if u.val < 25 then (if u.val < 24 then ⟨6, by decide⟩ else ⟨7, by decide⟩) else (if u.val < 26 then ⟨8, by decide⟩ else (if u.val < 27 then ⟨9, by decide⟩ else ⟨10, by decide⟩)))) else (if u.val < 33 then (if u.val < 30 then (if u.val < 29 then ⟨11, by decide⟩ else ⟨12, by decide⟩) else (if u.val < 31 then ⟨13, by decide⟩ else (if u.val < 32 then ⟨14, by decide⟩ else ⟨0, by decide⟩))) else (if u.val < 35 then (if u.val < 34 then ⟨17, by decide⟩ else ⟨18, by decide⟩) else (if u.val < 36 then ⟨19, by decide⟩ else (if u.val < 37 then ⟨20, by decide⟩ else ⟨21, by decide⟩)))))) else (if u.val < 57 then (if u.val < 47 then (if u.val < 42 then (if u.val < 40 then (if u.val < 39 then ⟨22, by decide⟩ else ⟨23, by decide⟩) else (if u.val < 41 then ⟨24, by decide⟩ else ⟨25, by decide⟩)) else (if u.val < 44 then (if u.val < 43 then ⟨26, by decide⟩ else ⟨27, by decide⟩) else (if u.val < 45 then ⟨28, by decide⟩ else (if u.val < 46 then ⟨29, by decide⟩ else ⟨30, by decide⟩)))) else (if u.val < 52 then (if u.val < 49 then (if u.val < 48 then ⟨32, by decide⟩ else ⟨33, by decide⟩) else (if u.val < 50 then ⟨34, by decide⟩ else (if u.val < 51 then ⟨35, by decide⟩ else ⟨36, by decide⟩))) else (if u.val < 54 then (if u.val < 53 then ⟨37, by decide⟩ else ⟨38, by decide⟩) else (if u.val < 55 then ⟨39, by decide⟩ else (if u.val < 56 then ⟨40, by decide⟩ else ⟨41, by decide⟩))))) else (if u.val < 66 then (if u.val < 61 then (if u.val < 59 then (if u.val < 58 then ⟨42, by decide⟩ else ⟨43, by decide⟩) else (if u.val < 60 then ⟨44, by decide⟩ else ⟨45, by decide⟩)) else (if u.val < 63 then (if u.val < 62 then ⟨47, by decide⟩ else ⟨48, by decide⟩) else (if u.val < 64 then ⟨49, by decide⟩ else (if u.val < 65 then ⟨50, by decide⟩ else ⟨51, by decide⟩)))) else (if u.val < 71 then (if u.val < 68 then (if u.val < 67 then ⟨52, by decide⟩ else ⟨53, by decide⟩) else (if u.val < 69 then ⟨54, by decide⟩ else (if u.val < 70 then ⟨55, by decide⟩ else ⟨56, by decide⟩))) else (if u.val < 73 then (if u.val < 72 then ⟨57, by decide⟩ else ⟨58, by decide⟩) else (if u.val < 74 then ⟨59, by decide⟩ else (if u.val < 75 then ⟨61, by decide⟩ else ⟨62, by decide⟩))))))) else (if u.val < 114 then (if u.val < 95 then (if u.val < 85 then (if u.val < 80 then (if u.val < 78 then (if u.val < 77 then ⟨63, by decide⟩ else ⟨64, by decide⟩) else (if u.val < 79 then ⟨65, by decide⟩ else ⟨66, by decide⟩)) else (if u.val < 82 then (if u.val < 81 then ⟨67, by decide⟩ else ⟨68, by decide⟩) else (if u.val < 83 then ⟨69, by decide⟩ else (if u.val < 84 then ⟨70, by decide⟩ else ⟨71, by decide⟩)))) else (if u.val < 90 then (if u.val < 87 then (if u.val < 86 then ⟨72, by decide⟩ else ⟨74, by decide⟩) else (if u.val < 88 then ⟨75, by decide⟩ else (if u.val < 89 then ⟨76, by decide⟩ else ⟨77, by decide⟩))) else (if u.val < 92 then (if u.val < 91 then ⟨78, by decide⟩ else ⟨79, by decide⟩) else (if u.val < 93 then ⟨80, by decide⟩ else (if u.val < 94 then ⟨81, by decide⟩ else ⟨82, by decide⟩))))) else (if u.val < 104 then (if u.val < 99 then (if u.val < 97 then (if u.val < 96 then ⟨83, by decide⟩ else ⟨84, by decide⟩) else (if u.val < 98 then ⟨86, by decide⟩ else ⟨87, by decide⟩)) else (if u.val < 101 then (if u.val < 100 then ⟨88, by decide⟩ else ⟨89, by decide⟩) else (if u.val < 102 then ⟨90, by decide⟩ else (if u.val < 103 then ⟨91, by decide⟩ else ⟨92, by decide⟩)))) else (if u.val < 109 then (if u.val < 106 then (if u.val < 105 then ⟨93, by decide⟩ else ⟨94, by decide⟩) else (if u.val < 107 then ⟨95, by decide⟩ else (if u.val < 108 then ⟨97, by decide⟩ else ⟨98, by decide⟩))) else (if u.val < 111 then (if u.val < 110 then ⟨99, by decide⟩ else ⟨100, by decide⟩) else (if u.val < 112 then ⟨101, by decide⟩ else (if u.val < 113 then ⟨102, by decide⟩ else ⟨103, by decide⟩)))))) else (if u.val < 133 then (if u.val < 123 then (if u.val < 118 then (if u.val < 116 then (if u.val < 115 then ⟨104, by decide⟩ else ⟨105, by decide⟩) else (if u.val < 117 then ⟨107, by decide⟩ else ⟨108, by decide⟩)) else (if u.val < 120 then (if u.val < 119 then ⟨109, by decide⟩ else ⟨110, by decide⟩) else (if u.val < 121 then ⟨111, by decide⟩ else (if u.val < 122 then ⟨112, by decide⟩ else ⟨113, by decide⟩)))) else (if u.val < 128 then (if u.val < 125 then (if u.val < 124 then ⟨114, by decide⟩ else ⟨116, by decide⟩) else (if u.val < 126 then ⟨117, by decide⟩ else (if u.val < 127 then ⟨118, by decide⟩ else ⟨119, by decide⟩))) else (if u.val < 130 then (if u.val < 129 then ⟨120, by decide⟩ else ⟨121, by decide⟩) else (if u.val < 131 then ⟨122, by decide⟩ else (if u.val < 132 then ⟨124, by decide⟩ else ⟨125, by decide⟩))))) else (if u.val < 143 then (if u.val < 138 then (if u.val < 135 then (if u.val < 134 then ⟨126, by decide⟩ else ⟨127, by decide⟩) else (if u.val < 136 then ⟨128, by decide⟩ else (if u.val < 137 then ⟨129, by decide⟩ else ⟨131, by decide⟩))) else (if u.val < 140 then (if u.val < 139 then ⟨132, by decide⟩ else ⟨133, by decide⟩) else (if u.val < 141 then ⟨134, by decide⟩ else (if u.val < 142 then ⟨135, by decide⟩ else ⟨137, by decide⟩)))) else (if u.val < 148 then (if u.val < 145 then (if u.val < 144 then ⟨138, by decide⟩ else ⟨139, by decide⟩) else (if u.val < 146 then ⟨140, by decide⟩ else (if u.val < 147 then ⟨142, by decide⟩ else ⟨143, by decide⟩))) else (if u.val < 150 then (if u.val < 149 then ⟨144, by decide⟩ else ⟨146, by decide⟩) else (if u.val < 151 then ⟨147, by decide⟩ else (if u.val < 152 then ⟨149, by decide⟩ else ⟨151, by decide⟩))))))))

private def gS_fun (u : Fin 153) : Fin 153 :=
  (if u.val < 76 then (if u.val < 38 then (if u.val < 19 then (if u.val < 9 then (if u.val < 4 then (if u.val < 2 then (if u.val < 1 then ⟨0, by decide⟩ else ⟨116, by decide⟩) else (if u.val < 3 then ⟨137, by decide⟩ else ⟨74, by decide⟩)) else (if u.val < 6 then (if u.val < 5 then ⟨131, by decide⟩ else ⟨149, by decide⟩) else (if u.val < 7 then ⟨142, by decide⟩ else (if u.val < 8 then ⟨47, by decide⟩ else ⟨151, by decide⟩)))) else (if u.val < 14 then (if u.val < 11 then (if u.val < 10 then ⟨86, by decide⟩ else ⟨61, by decide⟩) else (if u.val < 12 then ⟨107, by decide⟩ else (if u.val < 13 then ⟨146, by decide⟩ else ⟨97, by decide⟩))) else (if u.val < 16 then (if u.val < 15 then ⟨124, by decide⟩ else ⟨32, by decide⟩) else (if u.val < 17 then ⟨152, by decide⟩ else (if u.val < 18 then ⟨115, by decide⟩ else ⟨136, by decide⟩))))) else (if u.val < 28 then (if u.val < 23 then (if u.val < 21 then (if u.val < 20 then ⟨73, by decide⟩ else ⟨130, by decide⟩) else (if u.val < 22 then ⟨148, by decide⟩ else ⟨141, by decide⟩)) else (if u.val < 25 then (if u.val < 24 then ⟨46, by decide⟩ else ⟨150, by decide⟩) else (if u.val < 26 then ⟨85, by decide⟩ else (if u.val < 27 then ⟨60, by decide⟩ else ⟨106, by decide⟩)))) else (if u.val < 33 then (if u.val < 30 then (if u.val < 29 then ⟨145, by decide⟩ else ⟨96, by decide⟩) else (if u.val < 31 then ⟨123, by decide⟩ else (if u.val < 32 then ⟨31, by decide⟩ else ⟨15, by decide⟩))) else (if u.val < 35 then (if u.val < 34 then ⟨110, by decide⟩ else ⟨65, by decide⟩) else (if u.val < 36 then ⟨109, by decide⟩ else (if u.val < 37 then ⟨113, by decide⟩ else ⟨111, by decide⟩)))))) else (if u.val < 57 then (if u.val < 47 then (if u.val < 42 then (if u.val < 40 then (if u.val < 39 then ⟨38, by decide⟩ else ⟨114, by decide⟩) else (if u.val < 41 then ⟨77, by decide⟩ else ⟨52, by decide⟩)) else (if u.val < 44 then (if u.val < 43 then ⟨98, by decide⟩ else ⟨112, by decide⟩) else (if u.val < 45 then ⟨88, by decide⟩ else (if u.val < 46 then ⟨108, by decide⟩ else ⟨23, by decide⟩)))) else (if u.val < 52 then (if u.val < 49 then (if u.val < 48 then ⟨7, by decide⟩ else ⟨68, by decide⟩) else (if u.val < 50 then ⟨125, by decide⟩ else (if u.val < 51 then ⟨134, by decide⟩ else ⟨132, by decide⟩))) else (if u.val < 54 then (if u.val < 53 then ⟨41, by decide⟩ else ⟨135, by decide⟩) else (if u.val < 55 then ⟨80, by decide⟩ else (if u.val < 56 then ⟨55, by decide⟩ else ⟨101, by decide⟩))))) else (if u.val < 66 then (if u.val < 61 then (if u.val < 59 then (if u.val < 58 then ⟨133, by decide⟩ else ⟨91, by decide⟩) else (if u.val < 60 then ⟨118, by decide⟩ else ⟨26, by decide⟩)) else (if u.val < 63 then (if u.val < 62 then ⟨10, by decide⟩ else ⟨67, by decide⟩) else (if u.val < 64 then ⟨71, by decide⟩ else (if u.val < 65 then ⟨69, by decide⟩ else ⟨34, by decide⟩)))) else (if u.val < 71 then (if u.val < 68 then (if u.val < 67 then ⟨72, by decide⟩ else ⟨62, by decide⟩) else (if u.val < 69 then ⟨48, by decide⟩ else (if u.val < 70 then ⟨64, by decide⟩ else ⟨70, by decide⟩))) else (if u.val < 73 then (if u.val < 72 then ⟨63, by decide⟩ else ⟨66, by decide⟩) else (if u.val < 74 then ⟨19, by decide⟩ else (if u.val < 75 then ⟨3, by decide⟩ else ⟨128, by decide⟩))))))) else (if u.val < 114 then (if u.val < 95 then (if u.val < 85 then (if u.val < 80 then (if u.val < 78 then (if u.val < 77 then ⟨126, by decide⟩ else ⟨40, by decide⟩) else (if u.val < 79 then ⟨129, by decide⟩ else ⟨79, by decide⟩)) else (if u.val < 82 then (if u.val < 81 then ⟨54, by decide⟩ else ⟨100, by decide⟩) else (if u.val < 83 then ⟨127, by decide⟩ else (if u.val < 84 then ⟨90, by decide⟩ else ⟨117, by decide⟩)))) else (if u.val < 90 then (if u.val < 87 then (if u.val < 86 then ⟨25, by decide⟩ else ⟨9, by decide⟩) else (if u.val < 88 then ⟨139, by decide⟩ else (if u.val < 89 then ⟨44, by decide⟩ else ⟨147, by decide⟩))) else (if u.val < 92 then (if u.val < 91 then ⟨83, by decide⟩ else ⟨58, by decide⟩) else (if u.val < 93 then ⟨104, by decide⟩ else (if u.val < 94 then ⟨143, by decide⟩ else ⟨94, by decide⟩))))) else (if u.val < 104 then (if u.val < 99 then (if u.val < 97 then (if u.val < 96 then ⟨121, by decide⟩ else ⟨29, by decide⟩) else (if u.val < 98 then ⟨13, by decide⟩ else ⟨42, by decide⟩)) else (if u.val < 101 then (if u.val < 100 then ⟨140, by decide⟩ else ⟨81, by decide⟩) else (if u.val < 102 then ⟨56, by decide⟩ else (if u.val < 103 then ⟨102, by decide⟩ else ⟨138, by decide⟩)))) else (if u.val < 109 then (if u.val < 106 then (if u.val < 105 then ⟨92, by decide⟩ else ⟨119, by decide⟩) else (if u.val < 107 then ⟨27, by decide⟩ else (if u.val < 108 then ⟨11, by decide⟩ else ⟨45, by decide⟩))) else (if u.val < 111 then (if u.val < 110 then ⟨35, by decide⟩ else ⟨33, by decide⟩) else (if u.val < 112 then ⟨37, by decide⟩ else (if u.val < 113 then ⟨43, by decide⟩ else ⟨36, by decide⟩)))))) else (if u.val < 133 then (if u.val < 123 then (if u.val < 118 then (if u.val < 116 then (if u.val < 115 then ⟨39, by decide⟩ else ⟨17, by decide⟩) else (if u.val < 117 then ⟨1, by decide⟩ else ⟨84, by decide⟩)) else (if u.val < 120 then (if u.val < 119 then ⟨59, by decide⟩ else ⟨105, by decide⟩) else (if u.val < 121 then ⟨144, by decide⟩ else (if u.val < 122 then ⟨95, by decide⟩ else ⟨122, by decide⟩)))) else (if u.val < 128 then (if u.val < 125 then (if u.val < 124 then ⟨30, by decide⟩ else ⟨14, by decide⟩) else (if u.val < 126 then ⟨49, by decide⟩ else (if u.val < 127 then ⟨76, by decide⟩ else ⟨82, by decide⟩))) else (if u.val < 130 then (if u.val < 129 then ⟨75, by decide⟩ else ⟨78, by decide⟩) else (if u.val < 131 then ⟨20, by decide⟩ else (if u.val < 132 then ⟨4, by decide⟩ else ⟨51, by decide⟩))))) else (if u.val < 143 then (if u.val < 138 then (if u.val < 135 then (if u.val < 134 then ⟨57, by decide⟩ else ⟨50, by decide⟩) else (if u.val < 136 then ⟨53, by decide⟩ else (if u.val < 137 then ⟨18, by decide⟩ else ⟨2, by decide⟩))) else (if u.val < 140 then (if u.val < 139 then ⟨103, by decide⟩ else ⟨87, by decide⟩) else (if u.val < 141 then ⟨99, by decide⟩ else (if u.val < 142 then ⟨22, by decide⟩ else ⟨6, by decide⟩)))) else (if u.val < 148 then (if u.val < 145 then (if u.val < 144 then ⟨93, by decide⟩ else ⟨120, by decide⟩) else (if u.val < 146 then ⟨28, by decide⟩ else (if u.val < 147 then ⟨12, by decide⟩ else ⟨89, by decide⟩))) else (if u.val < 150 then (if u.val < 149 then ⟨21, by decide⟩ else ⟨5, by decide⟩) else (if u.val < 151 then ⟨24, by decide⟩ else (if u.val < 152 then ⟨8, by decide⟩ else ⟨16, by decide⟩))))))))

private def gS_inv (u : Fin 153) : Fin 153 :=
  (if u.val < 76 then (if u.val < 38 then (if u.val < 19 then (if u.val < 9 then (if u.val < 4 then (if u.val < 2 then (if u.val < 1 then ⟨0, by decide⟩ else ⟨116, by decide⟩) else (if u.val < 3 then ⟨137, by decide⟩ else ⟨74, by decide⟩)) else (if u.val < 6 then (if u.val < 5 then ⟨131, by decide⟩ else ⟨149, by decide⟩) else (if u.val < 7 then ⟨142, by decide⟩ else (if u.val < 8 then ⟨47, by decide⟩ else ⟨151, by decide⟩)))) else (if u.val < 14 then (if u.val < 11 then (if u.val < 10 then ⟨86, by decide⟩ else ⟨61, by decide⟩) else (if u.val < 12 then ⟨107, by decide⟩ else (if u.val < 13 then ⟨146, by decide⟩ else ⟨97, by decide⟩))) else (if u.val < 16 then (if u.val < 15 then ⟨124, by decide⟩ else ⟨32, by decide⟩) else (if u.val < 17 then ⟨152, by decide⟩ else (if u.val < 18 then ⟨115, by decide⟩ else ⟨136, by decide⟩))))) else (if u.val < 28 then (if u.val < 23 then (if u.val < 21 then (if u.val < 20 then ⟨73, by decide⟩ else ⟨130, by decide⟩) else (if u.val < 22 then ⟨148, by decide⟩ else ⟨141, by decide⟩)) else (if u.val < 25 then (if u.val < 24 then ⟨46, by decide⟩ else ⟨150, by decide⟩) else (if u.val < 26 then ⟨85, by decide⟩ else (if u.val < 27 then ⟨60, by decide⟩ else ⟨106, by decide⟩)))) else (if u.val < 33 then (if u.val < 30 then (if u.val < 29 then ⟨145, by decide⟩ else ⟨96, by decide⟩) else (if u.val < 31 then ⟨123, by decide⟩ else (if u.val < 32 then ⟨31, by decide⟩ else ⟨15, by decide⟩))) else (if u.val < 35 then (if u.val < 34 then ⟨110, by decide⟩ else ⟨65, by decide⟩) else (if u.val < 36 then ⟨109, by decide⟩ else (if u.val < 37 then ⟨113, by decide⟩ else ⟨111, by decide⟩)))))) else (if u.val < 57 then (if u.val < 47 then (if u.val < 42 then (if u.val < 40 then (if u.val < 39 then ⟨38, by decide⟩ else ⟨114, by decide⟩) else (if u.val < 41 then ⟨77, by decide⟩ else ⟨52, by decide⟩)) else (if u.val < 44 then (if u.val < 43 then ⟨98, by decide⟩ else ⟨112, by decide⟩) else (if u.val < 45 then ⟨88, by decide⟩ else (if u.val < 46 then ⟨108, by decide⟩ else ⟨23, by decide⟩)))) else (if u.val < 52 then (if u.val < 49 then (if u.val < 48 then ⟨7, by decide⟩ else ⟨68, by decide⟩) else (if u.val < 50 then ⟨125, by decide⟩ else (if u.val < 51 then ⟨134, by decide⟩ else ⟨132, by decide⟩))) else (if u.val < 54 then (if u.val < 53 then ⟨41, by decide⟩ else ⟨135, by decide⟩) else (if u.val < 55 then ⟨80, by decide⟩ else (if u.val < 56 then ⟨55, by decide⟩ else ⟨101, by decide⟩))))) else (if u.val < 66 then (if u.val < 61 then (if u.val < 59 then (if u.val < 58 then ⟨133, by decide⟩ else ⟨91, by decide⟩) else (if u.val < 60 then ⟨118, by decide⟩ else ⟨26, by decide⟩)) else (if u.val < 63 then (if u.val < 62 then ⟨10, by decide⟩ else ⟨67, by decide⟩) else (if u.val < 64 then ⟨71, by decide⟩ else (if u.val < 65 then ⟨69, by decide⟩ else ⟨34, by decide⟩)))) else (if u.val < 71 then (if u.val < 68 then (if u.val < 67 then ⟨72, by decide⟩ else ⟨62, by decide⟩) else (if u.val < 69 then ⟨48, by decide⟩ else (if u.val < 70 then ⟨64, by decide⟩ else ⟨70, by decide⟩))) else (if u.val < 73 then (if u.val < 72 then ⟨63, by decide⟩ else ⟨66, by decide⟩) else (if u.val < 74 then ⟨19, by decide⟩ else (if u.val < 75 then ⟨3, by decide⟩ else ⟨128, by decide⟩))))))) else (if u.val < 114 then (if u.val < 95 then (if u.val < 85 then (if u.val < 80 then (if u.val < 78 then (if u.val < 77 then ⟨126, by decide⟩ else ⟨40, by decide⟩) else (if u.val < 79 then ⟨129, by decide⟩ else ⟨79, by decide⟩)) else (if u.val < 82 then (if u.val < 81 then ⟨54, by decide⟩ else ⟨100, by decide⟩) else (if u.val < 83 then ⟨127, by decide⟩ else (if u.val < 84 then ⟨90, by decide⟩ else ⟨117, by decide⟩)))) else (if u.val < 90 then (if u.val < 87 then (if u.val < 86 then ⟨25, by decide⟩ else ⟨9, by decide⟩) else (if u.val < 88 then ⟨139, by decide⟩ else (if u.val < 89 then ⟨44, by decide⟩ else ⟨147, by decide⟩))) else (if u.val < 92 then (if u.val < 91 then ⟨83, by decide⟩ else ⟨58, by decide⟩) else (if u.val < 93 then ⟨104, by decide⟩ else (if u.val < 94 then ⟨143, by decide⟩ else ⟨94, by decide⟩))))) else (if u.val < 104 then (if u.val < 99 then (if u.val < 97 then (if u.val < 96 then ⟨121, by decide⟩ else ⟨29, by decide⟩) else (if u.val < 98 then ⟨13, by decide⟩ else ⟨42, by decide⟩)) else (if u.val < 101 then (if u.val < 100 then ⟨140, by decide⟩ else ⟨81, by decide⟩) else (if u.val < 102 then ⟨56, by decide⟩ else (if u.val < 103 then ⟨102, by decide⟩ else ⟨138, by decide⟩)))) else (if u.val < 109 then (if u.val < 106 then (if u.val < 105 then ⟨92, by decide⟩ else ⟨119, by decide⟩) else (if u.val < 107 then ⟨27, by decide⟩ else (if u.val < 108 then ⟨11, by decide⟩ else ⟨45, by decide⟩))) else (if u.val < 111 then (if u.val < 110 then ⟨35, by decide⟩ else ⟨33, by decide⟩) else (if u.val < 112 then ⟨37, by decide⟩ else (if u.val < 113 then ⟨43, by decide⟩ else ⟨36, by decide⟩)))))) else (if u.val < 133 then (if u.val < 123 then (if u.val < 118 then (if u.val < 116 then (if u.val < 115 then ⟨39, by decide⟩ else ⟨17, by decide⟩) else (if u.val < 117 then ⟨1, by decide⟩ else ⟨84, by decide⟩)) else (if u.val < 120 then (if u.val < 119 then ⟨59, by decide⟩ else ⟨105, by decide⟩) else (if u.val < 121 then ⟨144, by decide⟩ else (if u.val < 122 then ⟨95, by decide⟩ else ⟨122, by decide⟩)))) else (if u.val < 128 then (if u.val < 125 then (if u.val < 124 then ⟨30, by decide⟩ else ⟨14, by decide⟩) else (if u.val < 126 then ⟨49, by decide⟩ else (if u.val < 127 then ⟨76, by decide⟩ else ⟨82, by decide⟩))) else (if u.val < 130 then (if u.val < 129 then ⟨75, by decide⟩ else ⟨78, by decide⟩) else (if u.val < 131 then ⟨20, by decide⟩ else (if u.val < 132 then ⟨4, by decide⟩ else ⟨51, by decide⟩))))) else (if u.val < 143 then (if u.val < 138 then (if u.val < 135 then (if u.val < 134 then ⟨57, by decide⟩ else ⟨50, by decide⟩) else (if u.val < 136 then ⟨53, by decide⟩ else (if u.val < 137 then ⟨18, by decide⟩ else ⟨2, by decide⟩))) else (if u.val < 140 then (if u.val < 139 then ⟨103, by decide⟩ else ⟨87, by decide⟩) else (if u.val < 141 then ⟨99, by decide⟩ else (if u.val < 142 then ⟨22, by decide⟩ else ⟨6, by decide⟩)))) else (if u.val < 148 then (if u.val < 145 then (if u.val < 144 then ⟨93, by decide⟩ else ⟨120, by decide⟩) else (if u.val < 146 then ⟨28, by decide⟩ else (if u.val < 147 then ⟨12, by decide⟩ else ⟨89, by decide⟩))) else (if u.val < 150 then (if u.val < 149 then ⟨21, by decide⟩ else ⟨5, by decide⟩) else (if u.val < 151 then ⟨24, by decide⟩ else (if u.val < 152 then ⟨8, by decide⟩ else ⟨16, by decide⟩))))))))

private def gD_fun (u : Fin 153) : Fin 153 :=
  (if u.val < 76 then (if u.val < 38 then (if u.val < 19 then (if u.val < 9 then (if u.val < 4 then (if u.val < 2 then (if u.val < 1 then ⟨0, by decide⟩ else ⟨16, by decide⟩) else (if u.val < 3 then ⟨9, by decide⟩ else ⟨1, by decide⟩)) else (if u.val < 6 then (if u.val < 5 then ⟨10, by decide⟩ else ⟨2, by decide⟩) else (if u.val < 7 then ⟨11, by decide⟩ else (if u.val < 8 then ⟨3, by decide⟩ else ⟨12, by decide⟩)))) else (if u.val < 14 then (if u.val < 11 then (if u.val < 10 then ⟨4, by decide⟩ else ⟨13, by decide⟩) else (if u.val < 12 then ⟨5, by decide⟩ else (if u.val < 13 then ⟨14, by decide⟩ else ⟨6, by decide⟩))) else (if u.val < 16 then (if u.val < 15 then ⟨15, by decide⟩ else ⟨7, by decide⟩) else (if u.val < 17 then ⟨8, by decide⟩ else (if u.val < 18 then ⟨24, by decide⟩ else ⟨117, by decide⟩))))) else (if u.val < 28 then (if u.val < 23 then (if u.val < 21 then (if u.val < 20 then ⟨39, by decide⟩ else ⟨118, by decide⟩) else (if u.val < 22 then ⟨53, by decide⟩ else ⟨119, by decide⟩)) else (if u.val < 25 then (if u.val < 24 then ⟨66, by decide⟩ else ⟨120, by decide⟩) else (if u.val < 26 then ⟨78, by decide⟩ else (if u.val < 27 then ⟨121, by decide⟩ else ⟨89, by decide⟩)))) else (if u.val < 33 then (if u.val < 30 then (if u.val < 29 then ⟨122, by decide⟩ else ⟨99, by decide⟩) else (if u.val < 31 then ⟨123, by decide⟩ else (if u.val < 32 then ⟨108, by decide⟩ else ⟨124, by decide⟩))) else (if u.val < 35 then (if u.val < 34 then ⟨25, by decide⟩ else ⟨17, by decide⟩) else (if u.val < 36 then ⟨26, by decide⟩ else (if u.val < 37 then ⟨18, by decide⟩ else ⟨27, by decide⟩)))))) else (if u.val < 57 then (if u.val < 47 then (if u.val < 42 then (if u.val < 40 then (if u.val < 39 then ⟨19, by decide⟩ else ⟨28, by decide⟩) else (if u.val < 41 then ⟨20, by decide⟩ else ⟨29, by decide⟩)) else (if u.val < 44 then (if u.val < 43 then ⟨21, by decide⟩ else ⟨30, by decide⟩) else (if u.val < 45 then ⟨22, by decide⟩ else (if u.val < 46 then ⟨31, by decide⟩ else ⟨23, by decide⟩)))) else (if u.val < 52 then (if u.val < 49 then (if u.val < 48 then ⟨32, by decide⟩ else ⟨40, by decide⟩) else (if u.val < 50 then ⟨125, by decide⟩ else (if u.val < 51 then ⟨54, by decide⟩ else ⟨126, by decide⟩))) else (if u.val < 54 then (if u.val < 53 then ⟨67, by decide⟩ else ⟨127, by decide⟩) else (if u.val < 55 then ⟨79, by decide⟩ else (if u.val < 56 then ⟨128, by decide⟩ else ⟨90, by decide⟩))))) else (if u.val < 66 then (if u.val < 61 then (if u.val < 59 then (if u.val < 58 then ⟨129, by decide⟩ else ⟨100, by decide⟩) else (if u.val < 60 then ⟨130, by decide⟩ else ⟨109, by decide⟩)) else (if u.val < 63 then (if u.val < 62 then ⟨131, by decide⟩ else ⟨41, by decide⟩) else (if u.val < 64 then ⟨33, by decide⟩ else (if u.val < 65 then ⟨42, by decide⟩ else ⟨34, by decide⟩)))) else (if u.val < 71 then (if u.val < 68 then (if u.val < 67 then ⟨43, by decide⟩ else ⟨35, by decide⟩) else (if u.val < 69 then ⟨44, by decide⟩ else (if u.val < 70 then ⟨36, by decide⟩ else ⟨45, by decide⟩))) else (if u.val < 73 then (if u.val < 72 then ⟨37, by decide⟩ else ⟨46, by decide⟩) else (if u.val < 74 then ⟨38, by decide⟩ else (if u.val < 75 then ⟨47, by decide⟩ else ⟨55, by decide⟩))))))) else (if u.val < 114 then (if u.val < 95 then (if u.val < 85 then (if u.val < 80 then (if u.val < 78 then (if u.val < 77 then ⟨132, by decide⟩ else ⟨68, by decide⟩) else (if u.val < 79 then ⟨133, by decide⟩ else ⟨80, by decide⟩)) else (if u.val < 82 then (if u.val < 81 then ⟨134, by decide⟩ else ⟨91, by decide⟩) else (if u.val < 83 then ⟨135, by decide⟩ else (if u.val < 84 then ⟨101, by decide⟩ else ⟨136, by decide⟩)))) else (if u.val < 90 then (if u.val < 87 then (if u.val < 86 then ⟨110, by decide⟩ else ⟨137, by decide⟩) else (if u.val < 88 then ⟨56, by decide⟩ else (if u.val < 89 then ⟨48, by decide⟩ else ⟨57, by decide⟩))) else (if u.val < 92 then (if u.val < 91 then ⟨49, by decide⟩ else ⟨58, by decide⟩) else (if u.val < 93 then ⟨50, by decide⟩ else (if u.val < 94 then ⟨59, by decide⟩ else ⟨51, by decide⟩))))) else (if u.val < 104 then (if u.val < 99 then (if u.val < 97 then (if u.val < 96 then ⟨60, by decide⟩ else ⟨52, by decide⟩) else (if u.val < 98 then ⟨61, by decide⟩ else ⟨69, by decide⟩)) else (if u.val < 101 then (if u.val < 100 then ⟨138, by decide⟩ else ⟨81, by decide⟩) else (if u.val < 102 then ⟨139, by decide⟩ else (if u.val < 103 then ⟨92, by decide⟩ else ⟨140, by decide⟩)))) else (if u.val < 109 then (if u.val < 106 then (if u.val < 105 then ⟨102, by decide⟩ else ⟨141, by decide⟩) else (if u.val < 107 then ⟨111, by decide⟩ else (if u.val < 108 then ⟨142, by decide⟩ else ⟨70, by decide⟩))) else (if u.val < 111 then (if u.val < 110 then ⟨62, by decide⟩ else ⟨71, by decide⟩) else (if u.val < 112 then ⟨63, by decide⟩ else (if u.val < 113 then ⟨72, by decide⟩ else ⟨64, by decide⟩)))))) else (if u.val < 133 then (if u.val < 123 then (if u.val < 118 then (if u.val < 116 then (if u.val < 115 then ⟨73, by decide⟩ else ⟨65, by decide⟩) else (if u.val < 117 then ⟨74, by decide⟩ else ⟨82, by decide⟩)) else (if u.val < 120 then (if u.val < 119 then ⟨143, by decide⟩ else ⟨93, by decide⟩) else (if u.val < 121 then ⟨144, by decide⟩ else (if u.val < 122 then ⟨103, by decide⟩ else ⟨145, by decide⟩)))) else (if u.val < 128 then (if u.val < 125 then (if u.val < 124 then ⟨112, by decide⟩ else ⟨146, by decide⟩) else (if u.val < 126 then ⟨83, by decide⟩ else (if u.val < 127 then ⟨75, by decide⟩ else ⟨84, by decide⟩))) else (if u.val < 130 then (if u.val < 129 then ⟨76, by decide⟩ else ⟨85, by decide⟩) else (if u.val < 131 then ⟨77, by decide⟩ else (if u.val < 132 then ⟨86, by decide⟩ else ⟨94, by decide⟩))))) else (if u.val < 143 then (if u.val < 138 then (if u.val < 135 then (if u.val < 134 then ⟨147, by decide⟩ else ⟨104, by decide⟩) else (if u.val < 136 then ⟨148, by decide⟩ else (if u.val < 137 then ⟨113, by decide⟩ else ⟨149, by decide⟩))) else (if u.val < 140 then (if u.val < 139 then ⟨95, by decide⟩ else ⟨87, by decide⟩) else (if u.val < 141 then ⟨96, by decide⟩ else (if u.val < 142 then ⟨88, by decide⟩ else ⟨97, by decide⟩)))) else (if u.val < 148 then (if u.val < 145 then (if u.val < 144 then ⟨105, by decide⟩ else ⟨150, by decide⟩) else (if u.val < 146 then ⟨114, by decide⟩ else (if u.val < 147 then ⟨151, by decide⟩ else ⟨106, by decide⟩))) else (if u.val < 150 then (if u.val < 149 then ⟨98, by decide⟩ else ⟨107, by decide⟩) else (if u.val < 151 then ⟨115, by decide⟩ else (if u.val < 152 then ⟨152, by decide⟩ else ⟨116, by decide⟩))))))))

private def gD_inv (u : Fin 153) : Fin 153 :=
  (if u.val < 76 then (if u.val < 38 then (if u.val < 19 then (if u.val < 9 then (if u.val < 4 then (if u.val < 2 then (if u.val < 1 then ⟨0, by decide⟩ else ⟨3, by decide⟩) else (if u.val < 3 then ⟨5, by decide⟩ else ⟨7, by decide⟩)) else (if u.val < 6 then (if u.val < 5 then ⟨9, by decide⟩ else ⟨11, by decide⟩) else (if u.val < 7 then ⟨13, by decide⟩ else (if u.val < 8 then ⟨15, by decide⟩ else ⟨16, by decide⟩)))) else (if u.val < 14 then (if u.val < 11 then (if u.val < 10 then ⟨2, by decide⟩ else ⟨4, by decide⟩) else (if u.val < 12 then ⟨6, by decide⟩ else (if u.val < 13 then ⟨8, by decide⟩ else ⟨10, by decide⟩))) else (if u.val < 16 then (if u.val < 15 then ⟨12, by decide⟩ else ⟨14, by decide⟩) else (if u.val < 17 then ⟨1, by decide⟩ else (if u.val < 18 then ⟨34, by decide⟩ else ⟨36, by decide⟩))))) else (if u.val < 28 then (if u.val < 23 then (if u.val < 21 then (if u.val < 20 then ⟨38, by decide⟩ else ⟨40, by decide⟩) else (if u.val < 22 then ⟨42, by decide⟩ else ⟨44, by decide⟩)) else (if u.val < 25 then (if u.val < 24 then ⟨46, by decide⟩ else ⟨17, by decide⟩) else (if u.val < 26 then ⟨33, by decide⟩ else (if u.val < 27 then ⟨35, by decide⟩ else ⟨37, by decide⟩)))) else (if u.val < 33 then (if u.val < 30 then (if u.val < 29 then ⟨39, by decide⟩ else ⟨41, by decide⟩) else (if u.val < 31 then ⟨43, by decide⟩ else (if u.val < 32 then ⟨45, by decide⟩ else ⟨47, by decide⟩))) else (if u.val < 35 then (if u.val < 34 then ⟨63, by decide⟩ else ⟨65, by decide⟩) else (if u.val < 36 then ⟨67, by decide⟩ else (if u.val < 37 then ⟨69, by decide⟩ else ⟨71, by decide⟩)))))) else (if u.val < 57 then (if u.val < 47 then (if u.val < 42 then (if u.val < 40 then (if u.val < 39 then ⟨73, by decide⟩ else ⟨19, by decide⟩) else (if u.val < 41 then ⟨48, by decide⟩ else ⟨62, by decide⟩)) else (if u.val < 44 then (if u.val < 43 then ⟨64, by decide⟩ else ⟨66, by decide⟩) else (if u.val < 45 then ⟨68, by decide⟩ else (if u.val < 46 then ⟨70, by decide⟩ else ⟨72, by decide⟩)))) else (if u.val < 52 then (if u.val < 49 then (if u.val < 48 then ⟨74, by decide⟩ else ⟨88, by decide⟩) else (if u.val < 50 then ⟨90, by decide⟩ else (if u.val < 51 then ⟨92, by decide⟩ else ⟨94, by decide⟩))) else (if u.val < 54 then (if u.val < 53 then ⟨96, by decide⟩ else ⟨21, by decide⟩) else (if u.val < 55 then ⟨50, by decide⟩ else (if u.val < 56 then ⟨75, by decide⟩ else ⟨87, by decide⟩))))) else (if u.val < 66 then (if u.val < 61 then (if u.val < 59 then (if u.val < 58 then ⟨89, by decide⟩ else ⟨91, by decide⟩) else (if u.val < 60 then ⟨93, by decide⟩ else ⟨95, by decide⟩)) else (if u.val < 63 then (if u.val < 62 then ⟨97, by decide⟩ else ⟨109, by decide⟩) else (if u.val < 64 then ⟨111, by decide⟩ else (if u.val < 65 then ⟨113, by decide⟩ else ⟨115, by decide⟩)))) else (if u.val < 71 then (if u.val < 68 then (if u.val < 67 then ⟨23, by decide⟩ else ⟨52, by decide⟩) else (if u.val < 69 then ⟨77, by decide⟩ else (if u.val < 70 then ⟨98, by decide⟩ else ⟨108, by decide⟩))) else (if u.val < 73 then (if u.val < 72 then ⟨110, by decide⟩ else ⟨112, by decide⟩) else (if u.val < 74 then ⟨114, by decide⟩ else (if u.val < 75 then ⟨116, by decide⟩ else ⟨126, by decide⟩))))))) else (if u.val < 114 then (if u.val < 95 then (if u.val < 85 then (if u.val < 80 then (if u.val < 78 then (if u.val < 77 then ⟨128, by decide⟩ else ⟨130, by decide⟩) else (if u.val < 79 then ⟨25, by decide⟩ else ⟨54, by decide⟩)) else (if u.val < 82 then (if u.val < 81 then ⟨79, by decide⟩ else ⟨100, by decide⟩) else (if u.val < 83 then ⟨117, by decide⟩ else (if u.val < 84 then ⟨125, by decide⟩ else ⟨127, by decide⟩)))) else (if u.val < 90 then (if u.val < 87 then (if u.val < 86 then ⟨129, by decide⟩ else ⟨131, by decide⟩) else (if u.val < 88 then ⟨139, by decide⟩ else (if u.val < 89 then ⟨141, by decide⟩ else ⟨27, by decide⟩))) else (if u.val < 92 then (if u.val < 91 then ⟨56, by decide⟩ else ⟨81, by decide⟩) else (if u.val < 93 then ⟨102, by decide⟩ else (if u.val < 94 then ⟨119, by decide⟩ else ⟨132, by decide⟩))))) else (if u.val < 104 then (if u.val < 99 then (if u.val < 97 then (if u.val < 96 then ⟨138, by decide⟩ else ⟨140, by decide⟩) else (if u.val < 98 then ⟨142, by decide⟩ else ⟨148, by decide⟩)) else (if u.val < 101 then (if u.val < 100 then ⟨29, by decide⟩ else ⟨58, by decide⟩) else (if u.val < 102 then ⟨83, by decide⟩ else (if u.val < 103 then ⟨104, by decide⟩ else ⟨121, by decide⟩)))) else (if u.val < 109 then (if u.val < 106 then (if u.val < 105 then ⟨134, by decide⟩ else ⟨143, by decide⟩) else (if u.val < 107 then ⟨147, by decide⟩ else (if u.val < 108 then ⟨149, by decide⟩ else ⟨31, by decide⟩))) else (if u.val < 111 then (if u.val < 110 then ⟨60, by decide⟩ else ⟨85, by decide⟩) else (if u.val < 112 then ⟨106, by decide⟩ else (if u.val < 113 then ⟨123, by decide⟩ else ⟨136, by decide⟩)))))) else (if u.val < 133 then (if u.val < 123 then (if u.val < 118 then (if u.val < 116 then (if u.val < 115 then ⟨145, by decide⟩ else ⟨150, by decide⟩) else (if u.val < 117 then ⟨152, by decide⟩ else ⟨18, by decide⟩)) else (if u.val < 120 then (if u.val < 119 then ⟨20, by decide⟩ else ⟨22, by decide⟩) else (if u.val < 121 then ⟨24, by decide⟩ else (if u.val < 122 then ⟨26, by decide⟩ else ⟨28, by decide⟩)))) else (if u.val < 128 then (if u.val < 125 then (if u.val < 124 then ⟨30, by decide⟩ else ⟨32, by decide⟩) else (if u.val < 126 then ⟨49, by decide⟩ else (if u.val < 127 then ⟨51, by decide⟩ else ⟨53, by decide⟩))) else (if u.val < 130 then (if u.val < 129 then ⟨55, by decide⟩ else ⟨57, by decide⟩) else (if u.val < 131 then ⟨59, by decide⟩ else (if u.val < 132 then ⟨61, by decide⟩ else ⟨76, by decide⟩))))) else (if u.val < 143 then (if u.val < 138 then (if u.val < 135 then (if u.val < 134 then ⟨78, by decide⟩ else ⟨80, by decide⟩) else (if u.val < 136 then ⟨82, by decide⟩ else (if u.val < 137 then ⟨84, by decide⟩ else ⟨86, by decide⟩))) else (if u.val < 140 then (if u.val < 139 then ⟨99, by decide⟩ else ⟨101, by decide⟩) else (if u.val < 141 then ⟨103, by decide⟩ else (if u.val < 142 then ⟨105, by decide⟩ else ⟨107, by decide⟩)))) else (if u.val < 148 then (if u.val < 145 then (if u.val < 144 then ⟨118, by decide⟩ else ⟨120, by decide⟩) else (if u.val < 146 then ⟨122, by decide⟩ else (if u.val < 147 then ⟨124, by decide⟩ else ⟨133, by decide⟩))) else (if u.val < 150 then (if u.val < 149 then ⟨135, by decide⟩ else ⟨137, by decide⟩) else (if u.val < 151 then ⟨144, by decide⟩ else (if u.val < 152 then ⟨146, by decide⟩ else ⟨151, by decide⟩))))))))

private def gT_perm : Equiv.Perm (Fin 153) where
  toFun := gT_fun
  invFun := gT_inv
  left_inv := forall_fin153_of_check _ (by decide)
  right_inv := forall_fin153_of_check _ (by decide)

private def gS_perm : Equiv.Perm (Fin 153) where
  toFun := gS_fun
  invFun := gS_inv
  left_inv := forall_fin153_of_check _ (by decide)
  right_inv := forall_fin153_of_check _ (by decide)

private def gD_perm : Equiv.Perm (Fin 153) where
  toFun := gD_fun
  invFun := gD_inv
  left_inv := forall_fin153_of_check _ (by decide)
  right_inv := forall_fin153_of_check _ (by decide)

private lemma arc2958_irrefl : ∀ u : Fin 153, ¬ arc2958 u u :=
  forall_fin153_of_check _ (by decide)

private lemma check_pres2958 (p : Equiv.Perm (Fin 153))
    (h : checkPow2_2958 (fun u =>
      if hu : u < 153 then
        checkPow2_2958 (fun v =>
          if hv : v < 153 then
            decide (arc2958 (p ⟨u, hu⟩) (p ⟨v, hv⟩) ↔ arc2958 ⟨u, hu⟩ ⟨v, hv⟩)
          else true) 8 0
      else true) 8 0 = true) :
    ∀ u v : Fin 153, arc2958 (p u) (p v) ↔ arc2958 u v := by
  intro u v
  have h1 := checkPow2_2958_spec _ 8 0 u.val h (Nat.zero_le _) (by omega)
  simp only [u.isLt, ↓reduceDIte] at h1
  have h2 := checkPow2_2958_spec _ 8 0 v.val h1 (Nat.zero_le _) (by omega)
  simp only [v.isLt, ↓reduceDIte, decide_eq_true_eq] at h2
  exact h2

private lemma gT_pres : ∀ u v : Fin 153, arc2958 (gT_perm u) (gT_perm v) ↔ arc2958 u v :=
  check_pres2958 gT_perm (by decide)

private lemma gS_pres : ∀ u v : Fin 153, arc2958 (gS_perm u) (gS_perm v) ↔ arc2958 u v :=
  check_pres2958 gS_perm (by decide)

private lemma gD_pres : ∀ u v : Fin 153, arc2958 (gD_perm u) (gD_perm v) ↔ arc2958 u v :=
  check_pres2958 gD_perm (by decide)

private def genPerm2958 (i : Fin 3) : Equiv.Perm (Fin 153) :=
  match i.val with
  | 0 => gT_perm
  | 1 => gS_perm
  | _ => gD_perm

private lemma genPerm2958_pres (i : Fin 3) :
    ∀ u v : Fin 153, arc2958 (genPerm2958 i u) (genPerm2958 i v) ↔ arc2958 u v := by
  fin_cases i
  · exact gT_pres
  · exact gS_pres
  · exact gD_pres

private def evalWord2958 : List (Fin 3) → Equiv.Perm (Fin 153)
  | [] => Equiv.refl _
  | g :: gs => (evalWord2958 gs).trans (genPerm2958 g)

private lemma evalWord2958_pres : ∀ w : List (Fin 3),
    ∀ u v : Fin 153, arc2958 (evalWord2958 w u) (evalWord2958 w v) ↔ arc2958 u v
  | [] => fun _ _ => Iff.rfl
  | g :: gs => fun u v => by
    simp only [evalWord2958, Equiv.trans_apply]
    exact (genPerm2958_pres g _ _).trans (evalWord2958_pres gs u v)

private def wordFrom0_2958 (u : Fin 153) : List (Fin 3) :=
  (if u.val < 76 then (if u.val < 38 then (if u.val < 19 then (if u.val < 9 then (if u.val < 4 then (if u.val < 2 then (if u.val < 1 then [] else [2, 2, 1, 0, 0]) else (if u.val < 3 then [1, 0, 0, 2, 0] else [2, 1, 0, 0])) else (if u.val < 6 then (if u.val < 5 then [1, 0, 2, 0] else [1, 0, 2, 2, 0]) else (if u.val < 7 then [2, 2, 1, 0, 0, 0] else (if u.val < 8 then [1, 0, 0] else [2, 0, 1, 0])))) else (if u.val < 14 then (if u.val < 11 then (if u.val < 10 then [1, 2, 0, 2, 0] else [1, 0, 0, 0]) else (if u.val < 12 then [1, 2, 0, 2, 2, 0] else (if u.val < 13 then [1, 2, 2, 0] else [2, 1, 0, 0, 0]))) else (if u.val < 16 then (if u.val < 15 then [1, 2, 0] else [1, 0]) else (if u.val < 17 then [0, 1, 0] else (if u.val < 18 then [0, 0, 1, 0] else [0, 2, 2, 1, 0, 0]))))) else (if u.val < 28 then (if u.val < 23 then (if u.val < 21 then (if u.val < 20 then [0, 1, 0, 0, 2, 0] else [0, 2, 1, 0, 0]) else (if u.val < 22 then [0, 1, 0, 2, 0] else [0, 1, 0, 2, 2, 0])) else (if u.val < 25 then (if u.val < 24 then [0, 2, 2, 1, 0, 0, 0] else [0, 1, 0, 0]) else (if u.val < 26 then [0, 2, 0, 1, 0] else (if u.val < 27 then [0, 1, 2, 0, 2, 0] else [0, 1, 0, 0, 0])))) else (if u.val < 33 then (if u.val < 30 then (if u.val < 29 then [0, 1, 2, 0, 2, 2, 0] else [0, 1, 2, 2, 0]) else (if u.val < 31 then [0, 2, 1, 0, 0, 0] else (if u.val < 32 then [0, 1, 2, 0] else [0]))) else (if u.val < 35 then (if u.val < 34 then [0, 0, 0, 1, 0] else [0, 0, 2, 2, 1, 0, 0]) else (if u.val < 36 then [0, 0, 1, 0, 0, 2, 0] else (if u.val < 37 then [0, 0, 2, 1, 0, 0] else [0, 0, 1, 0, 2, 0])))))) else (if u.val < 57 then (if u.val < 47 then (if u.val < 42 then (if u.val < 40 then (if u.val < 39 then [0, 0, 1, 0, 2, 2, 0] else [2, 0, 1, 0, 0, 2, 0]) else (if u.val < 41 then [0, 0, 1, 0, 0] else [0, 0, 2, 0, 1, 0])) else (if u.val < 44 then (if u.val < 43 then [0, 0, 1, 2, 0, 2, 0] else [0, 0, 1, 0, 0, 0]) else (if u.val < 45 then [2, 2, 1, 0, 0, 1, 0, 0] else (if u.val < 46 then [1, 2, 0, 1, 2, 0] else [0, 0, 2, 1, 0, 0, 0])))) else (if u.val < 52 then (if u.val < 49 then (if u.val < 48 then [0, 0] else [0, 0, 0, 0, 1, 0]) else (if u.val < 50 then [0, 0, 0, 2, 2, 1, 0, 0] else (if u.val < 51 then [0, 0, 0, 1, 0, 0, 2, 0] else [0, 0, 0, 2, 1, 0, 0]))) else (if u.val < 54 then (if u.val < 53 then [1, 0, 0, 2, 0, 1, 0] else [2, 0, 1, 0, 2, 0]) else (if u.val < 55 then [0, 2, 0, 1, 0, 0, 2, 0] else (if u.val < 56 then [0, 0, 0, 1, 0, 0] else [0, 0, 0, 2, 0, 1, 0]))))) else (if u.val < 66 then (if u.val < 61 then (if u.val < 59 then (if u.val < 58 then [2, 2, 0, 1, 0, 0, 0] else [0, 0, 0, 1, 0, 0, 0]) else (if u.val < 60 then [1, 2, 0, 2, 1, 0, 0] else [1, 0, 1, 2, 0, 2, 0])) else (if u.val < 63 then (if u.val < 62 then [0, 0, 0] else [0, 0, 0, 0, 0, 1, 0]) else (if u.val < 64 then [2, 2, 1, 0, 1, 0, 0, 0] else (if u.val < 65 then [1, 0, 0, 0, 0, 1, 0, 0] else [2, 1, 0, 0, 1, 0])))) else (if u.val < 71 then (if u.val < 68 then (if u.val < 67 then [2, 0, 2, 2, 1, 0, 0, 0] else [0, 2, 0, 1, 0, 2, 0]) else (if u.val < 69 then [2, 1, 0, 0, 1, 0, 0] else (if u.val < 70 then [0, 0, 0, 0, 1, 0, 0] else [2, 2, 0, 1, 2, 0]))) else (if u.val < 73 then (if u.val < 72 then [2, 1, 0, 0, 0, 1, 0] else [0, 0, 0, 0, 1, 0, 0, 0]) else (if u.val < 74 then [1, 0, 1, 0, 0, 2, 0] else (if u.val < 75 then [0, 0, 0, 0] else [1, 0, 2, 0, 1, 0, 0]))))))) else (if u.val < 114 then (if u.val < 95 then (if u.val < 85 then (if u.val < 80 then (if u.val < 78 then (if u.val < 77 then [2, 0, 2, 0, 1, 0, 0] else [1, 0, 0, 1, 0, 0]) else (if u.val < 79 then [2, 0, 2, 0, 1, 0] else [0, 2, 0, 2, 2, 1, 0, 0, 0])) else (if u.val < 82 then (if u.val < 81 then [0, 0, 2, 0, 1, 0, 2, 0] else [1, 0, 2, 0, 1, 0, 0, 0]) else (if u.val < 83 then [2, 0, 2, 0, 1, 2, 0] else (if u.val < 84 then [0, 2, 2, 0, 1, 2, 0] else [1, 0, 2, 0, 1, 2, 0])))) else (if u.val < 90 then (if u.val < 87 then (if u.val < 86 then [1, 0, 2, 0, 1, 0] else [2, 0, 2, 0]) else (if u.val < 88 then [0, 1, 0, 2, 0, 1, 0, 0] else (if u.val < 89 then [0, 2, 0, 2, 0, 1, 0, 0] else [2, 0, 1, 0, 0, 0]))) else (if u.val < 92 then (if u.val < 91 then [0, 2, 0, 2, 0, 1, 0] else [1, 0, 0, 0, 1, 0, 0, 0]) else (if u.val < 93 then [0, 0, 0, 2, 0, 1, 0, 2, 0] else (if u.val < 94 then [1, 2, 2, 0, 2, 1, 0, 0] else [0, 2, 0, 2, 0, 1, 2, 0]))))) else (if u.val < 104 then (if u.val < 99 then (if u.val < 97 then (if u.val < 96 then [1, 2, 0, 1, 2, 0, 2, 0] else [1, 0, 1, 2, 2, 0]) else (if u.val < 98 then [0, 2, 0, 2, 0] else [2, 1, 0, 1, 0, 2, 0])) else (if u.val < 101 then (if u.val < 100 then [2, 0, 1, 2, 2, 0] else [0, 2, 0, 1, 0, 0, 0]) else (if u.val < 102 then [1, 0, 0, 0, 2, 0, 1, 0] else (if u.val < 103 then [0, 1, 0, 0, 0, 1, 0, 0, 0] else [2, 2, 0, 1, 2, 0, 2, 0])))) else (if u.val < 109 then (if u.val < 106 then (if u.val < 105 then [0, 1, 2, 2, 0, 2, 1, 0, 0] else [2, 2, 2, 0, 2, 1, 0, 0]) else (if u.val < 107 then [1, 0, 1, 0, 0, 0] else (if u.val < 108 then [2, 0, 2, 2, 0] else [2, 0, 1, 2, 0]))) else (if u.val < 111 then (if u.val < 110 then [0, 2, 0, 1, 2, 2, 0] else [1, 0, 0, 0, 1, 0]) else (if u.val < 112 then [2, 1, 0, 1, 0, 0, 0] else (if u.val < 113 then [1, 0, 0, 1, 0, 0, 0] else [1, 0, 0, 2, 1, 0, 0])))))) else (if u.val < 133 then (if u.val < 123 then (if u.val < 118 then (if u.val < 116 then (if u.val < 115 then [1, 2, 0, 1, 0, 0, 2, 0] else [1, 0, 0, 1, 0]) else (if u.val < 117 then [2, 1, 0, 1, 0] else [0, 2, 0, 1, 2, 0])) else (if u.val < 120 then (if u.val < 119 then [2, 0, 2, 1, 0, 0] else [0, 1, 0, 0, 0, 1, 0]) else (if u.val < 121 then [2, 0, 1, 0, 0] else (if u.val < 122 then [2, 0, 1, 2, 0, 2, 0] else [0, 1, 0, 0, 2, 1, 0, 0])))) else (if u.val < 128 then (if u.val < 125 then (if u.val < 124 then [1, 0, 2, 1, 0, 0, 0] else [2, 0]) else (if u.val < 126 then [0, 0, 2, 0, 1, 2, 0] else (if u.val < 127 then [0, 2, 0, 2, 1, 0, 0] else [2, 2, 0, 1, 0, 2, 0]))) else (if u.val < 130 then (if u.val < 129 then [0, 2, 0, 1, 0, 0] else [1, 2, 0, 2, 0, 1, 0]) else (if u.val < 131 then [1, 0, 2, 1, 0, 0] else (if u.val < 132 then [0, 2, 0] else [2, 2, 0, 2, 0, 1, 0, 0]))))) else (if u.val < 143 then (if u.val < 138 then (if u.val < 135 then (if u.val < 134 then [2, 2, 0, 2, 0, 1, 0] else [0, 2, 2, 0, 1, 0, 2, 0]) else (if u.val < 136 then [0, 0, 2, 0, 1, 0, 0] else (if u.val < 137 then [1, 0, 2, 2, 1, 0, 0] else [0, 0, 2, 0]))) else (if u.val < 140 then (if u.val < 139 then [2, 2, 0, 1, 2, 2, 0] else [0, 2, 2, 0, 2, 0, 1, 0]) else (if u.val < 141 then [1, 2, 0, 1, 2, 2, 0] else (if u.val < 142 then [1, 0, 1, 0, 2, 2, 0] else [0, 0, 0, 2, 0])))) else (if u.val < 148 then (if u.val < 145 then (if u.val < 144 then [2, 2, 0, 2, 1, 0, 0] else [1, 2, 0, 1, 0, 0]) else (if u.val < 146 then [1, 0, 1, 2, 0, 2, 2, 0] else (if u.val < 147 then [2, 2, 0] else [1, 2, 0, 1, 0, 0, 0]))) else (if u.val < 150 then (if u.val < 149 then [1, 0, 1, 0, 2, 0] else [0, 2, 2, 0]) else (if u.val < 151 then [1, 0, 1, 0, 0] else (if u.val < 152 then [2, 2, 2, 0] else [1, 0, 1, 0]))))))))

private lemma wordFrom0_spec : ∀ u : Fin 153, evalWord2958 (wordFrom0_2958 u) ⟨0, by decide⟩ = u :=
  forall_fin153_of_check _ (by decide)

private def stabRep2958 (u : Fin 153) : Fin 153 :=
  (if u.val < 76 then (if u.val < 38 then (if u.val < 19 then (if u.val < 9 then (if u.val < 4 then (if u.val < 2 then (if u.val < 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩) else (if u.val < 3 then ⟨2, by decide⟩ else ⟨1, by decide⟩)) else (if u.val < 6 then (if u.val < 5 then ⟨2, by decide⟩ else ⟨2, by decide⟩) else (if u.val < 7 then ⟨2, by decide⟩ else (if u.val < 8 then ⟨1, by decide⟩ else ⟨1, by decide⟩)))) else (if u.val < 14 then (if u.val < 11 then (if u.val < 10 then ⟨2, by decide⟩ else ⟨2, by decide⟩) else (if u.val < 12 then ⟨2, by decide⟩ else (if u.val < 13 then ⟨1, by decide⟩ else ⟨2, by decide⟩))) else (if u.val < 16 then (if u.val < 15 then ⟨1, by decide⟩ else ⟨1, by decide⟩) else (if u.val < 17 then ⟨1, by decide⟩ else (if u.val < 18 then ⟨17, by decide⟩ else ⟨18, by decide⟩))))) else (if u.val < 28 then (if u.val < 23 then (if u.val < 21 then (if u.val < 20 then ⟨19, by decide⟩ else ⟨20, by decide⟩) else (if u.val < 22 then ⟨18, by decide⟩ else ⟨20, by decide⟩)) else (if u.val < 25 then (if u.val < 24 then ⟨23, by decide⟩ else ⟨17, by decide⟩) else (if u.val < 26 then ⟨25, by decide⟩ else (if u.val < 27 then ⟨26, by decide⟩ else ⟨25, by decide⟩)))) else (if u.val < 33 then (if u.val < 30 then (if u.val < 29 then ⟨19, by decide⟩ else ⟨26, by decide⟩) else (if u.val < 31 then ⟨23, by decide⟩ else (if u.val < 32 then ⟨31, by decide⟩ else ⟨1, by decide⟩))) else (if u.val < 35 then (if u.val < 34 then ⟨25, by decide⟩ else ⟨17, by decide⟩) else (if u.val < 36 then ⟨26, by decide⟩ else (if u.val < 37 then ⟨18, by decide⟩ else ⟨25, by decide⟩)))))) else (if u.val < 57 then (if u.val < 47 then (if u.val < 42 then (if u.val < 40 then (if u.val < 39 then ⟨19, by decide⟩ else ⟨19, by decide⟩) else (if u.val < 41 then ⟨20, by decide⟩ else ⟨26, by decide⟩)) else (if u.val < 44 then (if u.val < 43 then ⟨18, by decide⟩ else ⟨23, by decide⟩) else (if u.val < 45 then ⟨20, by decide⟩ else (if u.val < 46 then ⟨31, by decide⟩ else ⟨23, by decide⟩)))) else (if u.val < 52 then (if u.val < 49 then (if u.val < 48 then ⟨1, by decide⟩ else ⟨20, by decide⟩) else (if u.val < 50 then ⟨49, by decide⟩ else (if u.val < 51 then ⟨50, by decide⟩ else ⟨51, by decide⟩))) else (if u.val < 54 then (if u.val < 53 then ⟨26, by decide⟩ else ⟨18, by decide⟩) else (if u.val < 55 then ⟨50, by decide⟩ else (if u.val < 56 then ⟨51, by decide⟩ else ⟨49, by decide⟩))))) else (if u.val < 66 then (if u.val < 61 then (if u.val < 59 then (if u.val < 58 then ⟨25, by decide⟩ else ⟨58, by decide⟩) else (if u.val < 60 then ⟨20, by decide⟩ else ⟨26, by decide⟩)) else (if u.val < 63 then (if u.val < 62 then ⟨2, by decide⟩ else ⟨26, by decide⟩) else (if u.val < 64 then ⟨25, by decide⟩ else (if u.val < 65 then ⟨18, by decide⟩ else ⟨17, by decide⟩)))) else (if u.val < 71 then (if u.val < 68 then (if u.val < 67 then ⟨23, by decide⟩ else ⟨26, by decide⟩) else (if u.val < 69 then ⟨20, by decide⟩ else (if u.val < 70 then ⟨18, by decide⟩ else ⟨31, by decide⟩))) else (if u.val < 73 then (if u.val < 72 then ⟨25, by decide⟩ else ⟨23, by decide⟩) else (if u.val < 74 then ⟨19, by decide⟩ else (if u.val < 75 then ⟨1, by decide⟩ else ⟨51, by decide⟩))))))) else (if u.val < 114 then (if u.val < 95 then (if u.val < 85 then (if u.val < 80 then (if u.val < 78 then (if u.val < 77 then ⟨51, by decide⟩ else ⟨20, by decide⟩) else (if u.val < 79 then ⟨25, by decide⟩ else ⟨50, by decide⟩)) else (if u.val < 82 then (if u.val < 81 then ⟨50, by decide⟩ else ⟨58, by decide⟩) else (if u.val < 83 then ⟨18, by decide⟩ else (if u.val < 84 then ⟨49, by decide⟩ else ⟨18, by decide⟩)))) else (if u.val < 90 then (if u.val < 87 then (if u.val < 86 then ⟨25, by decide⟩ else ⟨2, by decide⟩) else (if u.val < 88 then ⟨49, by decide⟩ else (if u.val < 89 then ⟨20, by decide⟩ else ⟨25, by decide⟩))) else (if u.val < 92 then (if u.val < 91 then ⟨49, by decide⟩ else ⟨58, by decide⟩) else (if u.val < 93 then ⟨50, by decide⟩ else (if u.val < 94 then ⟨20, by decide⟩ else ⟨51, by decide⟩))))) else (if u.val < 104 then (if u.val < 99 then (if u.val < 97 then (if u.val < 96 then ⟨26, by decide⟩ else ⟨26, by decide⟩) else (if u.val < 98 then ⟨2, by decide⟩ else ⟨18, by decide⟩)) else (if u.val < 101 then (if u.val < 100 then ⟨26, by decide⟩ else ⟨58, by decide⟩) else (if u.val < 102 then ⟨49, by decide⟩ else (if u.val < 103 then ⟨50, by decide⟩ else ⟨26, by decide⟩)))) else (if u.val < 109 then (if u.val < 106 then (if u.val < 105 then ⟨50, by decide⟩ else ⟨20, by decide⟩) else (if u.val < 107 then ⟨25, by decide⟩ else (if u.val < 108 then ⟨2, by decide⟩ else ⟨31, by decide⟩))) else (if u.val < 111 then (if u.val < 110 then ⟨26, by decide⟩ else ⟨25, by decide⟩) else (if u.val < 112 then ⟨25, by decide⟩ else (if u.val < 113 then ⟨23, by decide⟩ else ⟨18, by decide⟩)))))) else (if u.val < 133 then (if u.val < 123 then (if u.val < 118 then (if u.val < 116 then (if u.val < 115 then ⟨19, by decide⟩ else ⟨17, by decide⟩) else (if u.val < 117 then ⟨1, by decide⟩ else ⟨18, by decide⟩)) else (if u.val < 120 then (if u.val < 119 then ⟨20, by decide⟩ else ⟨20, by decide⟩) else (if u.val < 121 then ⟨17, by decide⟩ else (if u.val < 122 then ⟨26, by decide⟩ else ⟨19, by decide⟩)))) else (if u.val < 128 then (if u.val < 125 then (if u.val < 124 then ⟨23, by decide⟩ else ⟨1, by decide⟩) else (if u.val < 126 then ⟨49, by decide⟩ else (if u.val < 127 then ⟨51, by decide⟩ else ⟨18, by decide⟩))) else (if u.val < 130 then (if u.val < 129 then ⟨51, by decide⟩ else ⟨25, by decide⟩) else (if u.val < 131 then ⟨20, by decide⟩ else (if u.val < 132 then ⟨2, by decide⟩ else ⟨51, by decide⟩))))) else (if u.val < 143 then (if u.val < 138 then (if u.val < 135 then (if u.val < 134 then ⟨25, by decide⟩ else ⟨50, by decide⟩) else (if u.val < 136 then ⟨18, by decide⟩ else (if u.val < 137 then ⟨18, by decide⟩ else ⟨2, by decide⟩))) else (if u.val < 140 then (if u.val < 139 then ⟨26, by decide⟩ else ⟨49, by decide⟩) else (if u.val < 141 then ⟨26, by decide⟩ else (if u.val < 142 then ⟨20, by decide⟩ else ⟨2, by decide⟩)))) else (if u.val < 148 then (if u.val < 145 then (if u.val < 144 then ⟨20, by decide⟩ else ⟨17, by decide⟩) else (if u.val < 146 then ⟨19, by decide⟩ else (if u.val < 147 then ⟨1, by decide⟩ else ⟨25, by decide⟩))) else (if u.val < 150 then (if u.val < 149 then ⟨18, by decide⟩ else ⟨2, by decide⟩) else (if u.val < 151 then ⟨17, by decide⟩ else (if u.val < 152 then ⟨1, by decide⟩ else ⟨1, by decide⟩))))))))

private def stabWord2958 (u : Fin 153) : List (Fin 3) :=
  (if u.val < 76 then (if u.val < 38 then (if u.val < 19 then (if u.val < 9 then (if u.val < 4 then (if u.val < 2 then (if u.val < 1 then [] else []) else (if u.val < 3 then [] else [1, 2, 1])) else (if u.val < 6 then (if u.val < 5 then [2, 2] else [1, 2, 1]) else (if u.val < 7 then [1, 2, 2, 2, 1] else (if u.val < 8 then [1, 2, 2, 1] else [2, 2])))) else (if u.val < 14 then (if u.val < 11 then (if u.val < 10 then [2] else [2, 2, 2]) else (if u.val < 12 then [1, 2, 2, 1] else (if u.val < 13 then [2, 2, 2] else [2, 2, 2, 2]))) else (if u.val < 16 then (if u.val < 15 then [2, 2, 2, 2] else [1, 2, 2, 2, 1]) else (if u.val < 17 then [2] else (if u.val < 18 then [] else []))))) else (if u.val < 28 then (if u.val < 23 then (if u.val < 21 then (if u.val < 20 then [] else []) else (if u.val < 22 then [2, 2, 2, 2, 1] else [2, 2, 2, 2, 1])) else (if u.val < 25 then (if u.val < 24 then [] else [2]) else (if u.val < 26 then [] else (if u.val < 27 then [] else [2, 2, 2, 2, 1])))) else (if u.val < 33 then (if u.val < 30 then (if u.val < 29 then [2, 2] else [2, 2, 2, 2, 1]) else (if u.val < 31 then [2, 2, 2] else (if u.val < 32 then [] else [2, 2, 2, 1]))) else (if u.val < 35 then (if u.val < 34 then [1, 2, 1] else [1, 2, 1]) else (if u.val < 36 then [1, 2, 1] else (if u.val < 37 then [1, 2, 1] else [2, 2, 2, 1])))))) else (if u.val < 57 then (if u.val < 47 then (if u.val < 42 then (if u.val < 40 then (if u.val < 39 then [2, 1] else [2]) else (if u.val < 41 then [1, 2, 1] else [2, 2, 2, 1])) else (if u.val < 44 then (if u.val < 43 then [2, 2, 2, 1] else [2, 2]) else (if u.val < 45 then [2, 2, 2, 1] else (if u.val < 46 then [1, 2] else [1])))) else (if u.val < 52 then (if u.val < 49 then (if u.val < 48 then [2, 2, 1] else [1, 2, 2, 1]) else (if u.val < 50 then [] else (if u.val < 51 then [] else []))) else (if u.val < 54 then (if u.val < 53 then [1, 2, 2, 2, 1] else [1, 2, 2, 2]) else (if u.val < 55 then [2] else (if u.val < 56 then [2, 2, 2] else [1, 2, 2, 1]))))) else (if u.val < 66 then (if u.val < 61 then (if u.val < 59 then (if u.val < 58 then [1, 2, 2] else []) else (if u.val < 60 then [1, 2] else [1])) else (if u.val < 63 then (if u.val < 62 then [1, 2, 2, 2] else [2, 2, 1]) else (if u.val < 64 then [1, 2, 2, 1] else (if u.val < 65 then [2, 2, 1] else [2, 1])))) else (if u.val < 71 then (if u.val < 68 then (if u.val < 67 then [2] else [1, 2, 2, 1]) else (if u.val < 69 then [2, 2, 1] else (if u.val < 70 then [1, 2, 2, 1] else [2, 2]))) else (if u.val < 73 then (if u.val < 72 then [2, 2, 1] else [1, 2]) else (if u.val < 74 then [1] else (if u.val < 75 then [2, 1] else [2, 2]))))))) else (if u.val < 114 then (if u.val < 95 then (if u.val < 85 then (if u.val < 80 then (if u.val < 78 then (if u.val < 77 then [1, 2] else [2, 1]) else (if u.val < 79 then [2] else [2, 2])) else (if u.val < 82 then (if u.val < 81 then [1, 2] else [1, 2]) else (if u.val < 83 then [2, 2] else (if u.val < 84 then [2, 1] else [1, 2])))) else (if u.val < 90 then (if u.val < 87 then (if u.val < 86 then [1] else [1, 2]) else (if u.val < 88 then [1, 2, 2, 2, 1] else (if u.val < 89 then [1, 2, 2, 2, 1] else [1, 2, 2, 2]))) else (if u.val < 92 then (if u.val < 91 then [1, 2, 1] else [1]) else (if u.val < 93 then [1, 2, 1] else (if u.val < 94 then [1, 2, 2] else [2, 1]))))) else (if u.val < 104 then (if u.val < 99 then (if u.val < 97 then (if u.val < 96 then [1, 2] else [2, 2, 2, 2]) else (if u.val < 98 then [2, 2, 2, 2, 1] else [1, 2, 2, 2, 1])) else (if u.val < 101 then (if u.val < 100 then [1, 2, 2, 2] else [2]) else (if u.val < 102 then [2, 2, 1] else (if u.val < 103 then [2, 2, 1] else [2, 2])))) else (if u.val < 109 then (if u.val < 106 then (if u.val < 105 then [2, 1] else [2, 2, 2]) else (if u.val < 107 then [2, 2, 2, 2] else (if u.val < 108 then [2, 2, 1] else [2]))) else (if u.val < 111 then (if u.val < 110 then [2, 1] else [2, 1]) else (if u.val < 112 then [1, 2, 2, 2, 1] else (if u.val < 113 then [1, 2, 2] else [2, 1])))))) else (if u.val < 133 then (if u.val < 123 then (if u.val < 118 then (if u.val < 116 then (if u.val < 115 then [1, 2] else [1]) else (if u.val < 117 then [1] else [2])) else (if u.val < 120 then (if u.val < 119 then [2] else [1, 2, 2, 2]) else (if u.val < 121 then [2, 2] else (if u.val < 122 then [2] else [2, 2, 2])))) else (if u.val < 128 then (if u.val < 125 then (if u.val < 124 then [1, 2, 2, 2] else [2, 2, 2, 2, 1]) else (if u.val < 126 then [1] else (if u.val < 127 then [2] else [1, 2, 2]))) else (if u.val < 130 then (if u.val < 129 then [1, 2, 2] else [1, 2]) else (if u.val < 131 then [1] else (if u.val < 132 then [1, 2, 2] else [1]))))) else (if u.val < 143 then (if u.val < 138 then (if u.val < 135 then (if u.val < 134 then [2, 2] else [1]) else (if u.val < 136 then [2, 2, 2] else (if u.val < 137 then [1] else [1]))) else (if u.val < 140 then (if u.val < 139 then [1, 2, 2] else [2, 2, 2, 1]) else (if u.val < 141 then [2, 2, 2] else (if u.val < 142 then [2, 2, 2, 2] else [2, 2, 2, 1])))) else (if u.val < 148 then (if u.val < 145 then (if u.val < 144 then [2, 2] else [1, 2, 2]) else (if u.val < 146 then [1, 2, 2] else (if u.val < 147 then [1, 2, 2, 2] else [2, 2, 2]))) else (if u.val < 150 then (if u.val < 149 then [2, 2, 2, 2] else [2, 1]) else (if u.val < 151 then [1, 2] else (if u.val < 152 then [1, 2, 2] else [1, 2]))))))))

private lemma stabWord_fixes0 : ∀ u : Fin 153, evalWord2958 (stabWord2958 u) ⟨0, by decide⟩ = ⟨0, by decide⟩ :=
  forall_fin153_of_check _ (by decide)

private lemma stabWord_maps : ∀ u : Fin 153, u ≠ ⟨0, by decide⟩ →
    evalWord2958 (stabWord2958 u) (stabRep2958 u) = u :=
  forall_fin153_of_check _ (by decide)

private lemma bridge2958_2 (related : Fin 153 → Fin 153 → Prop)
    (heq : Equivalence related)
    (hinv : ∀ perm : Equiv.Perm (Fin 153),
      (∀ u v, arc2958 (perm u) (perm v) ↔ arc2958 u v) →
      ∀ u v, related (perm u) (perm v) ↔ related u v)
    (hr : related ⟨0, by decide⟩ ⟨2, by decide⟩) :
    related ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  have hs0 : related ⟨0, by decide⟩ ⟨2, by decide⟩ := by
    have h0 : evalWord2958 [] ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
    have h1 : evalWord2958 [] ⟨2, by decide⟩ = ⟨2, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 []) (evalWord2958_pres []) ⟨0, by decide⟩ ⟨2, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  have hs1 : related ⟨2, by decide⟩ ⟨1, by decide⟩ := by
    have h0 : evalWord2958 [2, 2, 2, 1, 0, 1] ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
    have h1 : evalWord2958 [2, 2, 2, 1, 0, 1] ⟨2, by decide⟩ = ⟨2, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [2, 2, 2, 1, 0, 1]) (evalWord2958_pres [2, 2, 2, 1, 0, 1]) ⟨0, by decide⟩ ⟨2, by decide⟩).mpr hr
    rw [h0, h1] at h2
    exact heq.symm h2
  exact heq.trans (hs0) hs1

private lemma bridge2958_17 (related : Fin 153 → Fin 153 → Prop)
    (heq : Equivalence related)
    (hinv : ∀ perm : Equiv.Perm (Fin 153),
      (∀ u v, arc2958 (perm u) (perm v) ↔ arc2958 u v) →
      ∀ u v, related (perm u) (perm v) ↔ related u v)
    (hr : related ⟨0, by decide⟩ ⟨17, by decide⟩) :
    related ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  have hs0 : related ⟨0, by decide⟩ ⟨24, by decide⟩ := by
    have h0 : evalWord2958 [2] ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
    have h1 : evalWord2958 [2] ⟨17, by decide⟩ = ⟨24, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [2]) (evalWord2958_pres [2]) ⟨0, by decide⟩ ⟨17, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  have hs1 : related ⟨24, by decide⟩ ⟨84, by decide⟩ := by
    have h0 : evalWord2958 [0, 2, 1, 0] ⟨0, by decide⟩ = ⟨24, by decide⟩ := by decide
    have h1 : evalWord2958 [0, 2, 1, 0] ⟨17, by decide⟩ = ⟨84, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [0, 2, 1, 0]) (evalWord2958_pres [0, 2, 1, 0]) ⟨0, by decide⟩ ⟨17, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  have hs2 : related ⟨84, by decide⟩ ⟨1, by decide⟩ := by
    have h0 : evalWord2958 [0, 0, 1, 2, 0, 2, 1] ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
    have h1 : evalWord2958 [0, 0, 1, 2, 0, 2, 1] ⟨17, by decide⟩ = ⟨84, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [0, 0, 1, 2, 0, 2, 1]) (evalWord2958_pres [0, 0, 1, 2, 0, 2, 1]) ⟨0, by decide⟩ ⟨17, by decide⟩).mpr hr
    rw [h0, h1] at h2
    exact heq.symm h2
  exact heq.trans (heq.trans (hs0) hs1) hs2

private lemma bridge2958_18 (related : Fin 153 → Fin 153 → Prop)
    (heq : Equivalence related)
    (hinv : ∀ perm : Equiv.Perm (Fin 153),
      (∀ u v, arc2958 (perm u) (perm v) ↔ arc2958 u v) →
      ∀ u v, related (perm u) (perm v) ↔ related u v)
    (hr : related ⟨0, by decide⟩ ⟨18, by decide⟩) :
    related ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  have hs0 : related ⟨0, by decide⟩ ⟨113, by decide⟩ := by
    have h0 : evalWord2958 [2, 1] ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
    have h1 : evalWord2958 [2, 1] ⟨18, by decide⟩ = ⟨113, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [2, 1]) (evalWord2958_pres [2, 1]) ⟨0, by decide⟩ ⟨18, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  have hs1 : related ⟨113, by decide⟩ ⟨1, by decide⟩ := by
    have h0 : evalWord2958 [1, 0, 2, 0, 2, 2, 0] ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
    have h1 : evalWord2958 [1, 0, 2, 0, 2, 2, 0] ⟨18, by decide⟩ = ⟨113, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [1, 0, 2, 0, 2, 2, 0]) (evalWord2958_pres [1, 0, 2, 0, 2, 2, 0]) ⟨0, by decide⟩ ⟨18, by decide⟩).mpr hr
    rw [h0, h1] at h2
    exact heq.symm h2
  exact heq.trans (hs0) hs1

private lemma bridge2958_19 (related : Fin 153 → Fin 153 → Prop)
    (heq : Equivalence related)
    (hinv : ∀ perm : Equiv.Perm (Fin 153),
      (∀ u v, arc2958 (perm u) (perm v) ↔ arc2958 u v) →
      ∀ u v, related (perm u) (perm v) ↔ related u v)
    (hr : related ⟨0, by decide⟩ ⟨19, by decide⟩) :
    related ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  have hs0 : related ⟨0, by decide⟩ ⟨125, by decide⟩ := by
    have h0 : evalWord2958 [0, 2, 0, 2, 2, 2, 1, 0, 1] ⟨0, by decide⟩ = ⟨125, by decide⟩ := by decide
    have h1 : evalWord2958 [0, 2, 0, 2, 2, 2, 1, 0, 1] ⟨19, by decide⟩ = ⟨0, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [0, 2, 0, 2, 2, 2, 1, 0, 1]) (evalWord2958_pres [0, 2, 0, 2, 2, 2, 1, 0, 1]) ⟨0, by decide⟩ ⟨19, by decide⟩).mpr hr
    rw [h0, h1] at h2
    exact heq.symm h2
  have hs1 : related ⟨125, by decide⟩ ⟨1, by decide⟩ := by
    have h0 : evalWord2958 [0, 2, 0, 2, 2, 2, 1, 0] ⟨0, by decide⟩ = ⟨125, by decide⟩ := by decide
    have h1 : evalWord2958 [0, 2, 0, 2, 2, 2, 1, 0] ⟨19, by decide⟩ = ⟨1, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [0, 2, 0, 2, 2, 2, 1, 0]) (evalWord2958_pres [0, 2, 0, 2, 2, 2, 1, 0]) ⟨0, by decide⟩ ⟨19, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  exact heq.trans (hs0) hs1

private lemma bridge2958_20 (related : Fin 153 → Fin 153 → Prop)
    (heq : Equivalence related)
    (hinv : ∀ perm : Equiv.Perm (Fin 153),
      (∀ u v, arc2958 (perm u) (perm v) ↔ arc2958 u v) →
      ∀ u v, related (perm u) (perm v) ↔ related u v)
    (hr : related ⟨0, by decide⟩ ⟨20, by decide⟩) :
    related ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  have hs0 : related ⟨0, by decide⟩ ⟨141, by decide⟩ := by
    have h0 : evalWord2958 [2, 2, 2, 2] ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
    have h1 : evalWord2958 [2, 2, 2, 2] ⟨20, by decide⟩ = ⟨141, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [2, 2, 2, 2]) (evalWord2958_pres [2, 2, 2, 2]) ⟨0, by decide⟩ ⟨20, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  have hs1 : related ⟨141, by decide⟩ ⟨1, by decide⟩ := by
    have h0 : evalWord2958 [0, 0, 1, 2, 0, 2] ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
    have h1 : evalWord2958 [0, 0, 1, 2, 0, 2] ⟨20, by decide⟩ = ⟨141, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [0, 0, 1, 2, 0, 2]) (evalWord2958_pres [0, 0, 1, 2, 0, 2]) ⟨0, by decide⟩ ⟨20, by decide⟩).mpr hr
    rw [h0, h1] at h2
    exact heq.symm h2
  exact heq.trans (hs0) hs1

private lemma bridge2958_23 (related : Fin 153 → Fin 153 → Prop)
    (heq : Equivalence related)
    (hinv : ∀ perm : Equiv.Perm (Fin 153),
      (∀ u v, arc2958 (perm u) (perm v) ↔ arc2958 u v) →
      ∀ u v, related (perm u) (perm v) ↔ related u v)
    (hr : related ⟨0, by decide⟩ ⟨23, by decide⟩) :
    related ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  have hs0 : related ⟨0, by decide⟩ ⟨30, by decide⟩ := by
    have h0 : evalWord2958 [2, 2, 2] ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
    have h1 : evalWord2958 [2, 2, 2] ⟨23, by decide⟩ = ⟨30, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [2, 2, 2]) (evalWord2958_pres [2, 2, 2]) ⟨0, by decide⟩ ⟨23, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  have hs1 : related ⟨30, by decide⟩ ⟨1, by decide⟩ := by
    have h0 : evalWord2958 [0, 0, 1, 2, 0] ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
    have h1 : evalWord2958 [0, 0, 1, 2, 0] ⟨23, by decide⟩ = ⟨30, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [0, 0, 1, 2, 0]) (evalWord2958_pres [0, 0, 1, 2, 0]) ⟨0, by decide⟩ ⟨23, by decide⟩).mpr hr
    rw [h0, h1] at h2
    exact heq.symm h2
  exact heq.trans (hs0) hs1

private lemma bridge2958_25 (related : Fin 153 → Fin 153 → Prop)
    (heq : Equivalence related)
    (hinv : ∀ perm : Equiv.Perm (Fin 153),
      (∀ u v, arc2958 (perm u) (perm v) ↔ arc2958 u v) →
      ∀ u v, related (perm u) (perm v) ↔ related u v)
    (hr : related ⟨0, by decide⟩ ⟨25, by decide⟩) :
    related ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  have hs0 : related ⟨0, by decide⟩ ⟨78, by decide⟩ := by
    have h0 : evalWord2958 [2] ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
    have h1 : evalWord2958 [2] ⟨25, by decide⟩ = ⟨78, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [2]) (evalWord2958_pres [2]) ⟨0, by decide⟩ ⟨25, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  have hs1 : related ⟨78, by decide⟩ ⟨1, by decide⟩ := by
    have h0 : evalWord2958 [2, 0, 2, 0, 1, 0, 2] ⟨0, by decide⟩ = ⟨78, by decide⟩ := by decide
    have h1 : evalWord2958 [2, 0, 2, 0, 1, 0, 2] ⟨25, by decide⟩ = ⟨1, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [2, 0, 2, 0, 1, 0, 2]) (evalWord2958_pres [2, 0, 2, 0, 1, 0, 2]) ⟨0, by decide⟩ ⟨25, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  exact heq.trans (hs0) hs1

private lemma bridge2958_26 (related : Fin 153 → Fin 153 → Prop)
    (heq : Equivalence related)
    (hinv : ∀ perm : Equiv.Perm (Fin 153),
      (∀ u v, arc2958 (perm u) (perm v) ↔ arc2958 u v) →
      ∀ u v, related (perm u) (perm v) ↔ related u v)
    (hr : related ⟨0, by decide⟩ ⟨26, by decide⟩) :
    related ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  have hs0 : related ⟨0, by decide⟩ ⟨103, by decide⟩ := by
    have h0 : evalWord2958 [2, 2] ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
    have h1 : evalWord2958 [2, 2] ⟨26, by decide⟩ = ⟨103, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [2, 2]) (evalWord2958_pres [2, 2]) ⟨0, by decide⟩ ⟨26, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  have hs1 : related ⟨103, by decide⟩ ⟨1, by decide⟩ := by
    have h0 : evalWord2958 [2, 2, 0, 1, 2, 0, 2, 0] ⟨0, by decide⟩ = ⟨103, by decide⟩ := by decide
    have h1 : evalWord2958 [2, 2, 0, 1, 2, 0, 2, 0] ⟨26, by decide⟩ = ⟨1, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [2, 2, 0, 1, 2, 0, 2, 0]) (evalWord2958_pres [2, 2, 0, 1, 2, 0, 2, 0]) ⟨0, by decide⟩ ⟨26, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  exact heq.trans (hs0) hs1

private lemma bridge2958_31 (related : Fin 153 → Fin 153 → Prop)
    (heq : Equivalence related)
    (hinv : ∀ perm : Equiv.Perm (Fin 153),
      (∀ u v, arc2958 (perm u) (perm v) ↔ arc2958 u v) →
      ∀ u v, related (perm u) (perm v) ↔ related u v)
    (hr : related ⟨0, by decide⟩ ⟨31, by decide⟩) :
    related ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  have hs0 : related ⟨0, by decide⟩ ⟨31, by decide⟩ := by
    have h0 : evalWord2958 [] ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
    have h1 : evalWord2958 [] ⟨31, by decide⟩ = ⟨31, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 []) (evalWord2958_pres []) ⟨0, by decide⟩ ⟨31, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  have hs1 : related ⟨31, by decide⟩ ⟨50, by decide⟩ := by
    have h0 : evalWord2958 [1, 0, 1, 2, 0, 2] ⟨0, by decide⟩ = ⟨31, by decide⟩ := by decide
    have h1 : evalWord2958 [1, 0, 1, 2, 0, 2] ⟨31, by decide⟩ = ⟨50, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [1, 0, 1, 2, 0, 2]) (evalWord2958_pres [1, 0, 1, 2, 0, 2]) ⟨0, by decide⟩ ⟨31, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  have hs2 : related ⟨50, by decide⟩ ⟨140, by decide⟩ := by
    have h0 : evalWord2958 [1, 2, 0, 2, 2, 0, 1, 0, 2] ⟨0, by decide⟩ = ⟨140, by decide⟩ := by decide
    have h1 : evalWord2958 [1, 2, 0, 2, 2, 0, 1, 0, 2] ⟨31, by decide⟩ = ⟨50, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [1, 2, 0, 2, 2, 0, 1, 0, 2]) (evalWord2958_pres [1, 2, 0, 2, 2, 0, 1, 0, 2]) ⟨0, by decide⟩ ⟨31, by decide⟩).mpr hr
    rw [h0, h1] at h2
    exact heq.symm h2
  have hs3 : related ⟨140, by decide⟩ ⟨1, by decide⟩ := by
    have h0 : evalWord2958 [0, 0, 1, 2, 0, 2] ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
    have h1 : evalWord2958 [0, 0, 1, 2, 0, 2] ⟨31, by decide⟩ = ⟨140, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [0, 0, 1, 2, 0, 2]) (evalWord2958_pres [0, 0, 1, 2, 0, 2]) ⟨0, by decide⟩ ⟨31, by decide⟩).mpr hr
    rw [h0, h1] at h2
    exact heq.symm h2
  exact heq.trans (heq.trans (heq.trans (hs0) hs1) hs2) hs3

private lemma bridge2958_49 (related : Fin 153 → Fin 153 → Prop)
    (heq : Equivalence related)
    (hinv : ∀ perm : Equiv.Perm (Fin 153),
      (∀ u v, arc2958 (perm u) (perm v) ↔ arc2958 u v) →
      ∀ u v, related (perm u) (perm v) ↔ related u v)
    (hr : related ⟨0, by decide⟩ ⟨49, by decide⟩) :
    related ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  have hs0 : related ⟨0, by decide⟩ ⟨125, by decide⟩ := by
    have h0 : evalWord2958 [1] ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
    have h1 : evalWord2958 [1] ⟨49, by decide⟩ = ⟨125, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [1]) (evalWord2958_pres [1]) ⟨0, by decide⟩ ⟨49, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  have hs1 : related ⟨125, by decide⟩ ⟨1, by decide⟩ := by
    have h0 : evalWord2958 [1, 2, 0, 2, 2, 2, 0] ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
    have h1 : evalWord2958 [1, 2, 0, 2, 2, 2, 0] ⟨49, by decide⟩ = ⟨125, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [1, 2, 0, 2, 2, 2, 0]) (evalWord2958_pres [1, 2, 0, 2, 2, 2, 0]) ⟨0, by decide⟩ ⟨49, by decide⟩).mpr hr
    rw [h0, h1] at h2
    exact heq.symm h2
  exact heq.trans (hs0) hs1

private lemma bridge2958_50 (related : Fin 153 → Fin 153 → Prop)
    (heq : Equivalence related)
    (hinv : ∀ perm : Equiv.Perm (Fin 153),
      (∀ u v, arc2958 (perm u) (perm v) ↔ arc2958 u v) →
      ∀ u v, related (perm u) (perm v) ↔ related u v)
    (hr : related ⟨0, by decide⟩ ⟨50, by decide⟩) :
    related ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  have hs0 : related ⟨0, by decide⟩ ⟨50, by decide⟩ := by
    have h0 : evalWord2958 [] ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
    have h1 : evalWord2958 [] ⟨50, by decide⟩ = ⟨50, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 []) (evalWord2958_pres []) ⟨0, by decide⟩ ⟨50, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  have hs1 : related ⟨50, by decide⟩ ⟨1, by decide⟩ := by
    have h0 : evalWord2958 [0, 0, 1, 2, 0, 2, 1] ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
    have h1 : evalWord2958 [0, 0, 1, 2, 0, 2, 1] ⟨50, by decide⟩ = ⟨50, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [0, 0, 1, 2, 0, 2, 1]) (evalWord2958_pres [0, 0, 1, 2, 0, 2, 1]) ⟨0, by decide⟩ ⟨50, by decide⟩).mpr hr
    rw [h0, h1] at h2
    exact heq.symm h2
  exact heq.trans (hs0) hs1

private lemma bridge2958_51 (related : Fin 153 → Fin 153 → Prop)
    (heq : Equivalence related)
    (hinv : ∀ perm : Equiv.Perm (Fin 153),
      (∀ u v, arc2958 (perm u) (perm v) ↔ arc2958 u v) →
      ∀ u v, related (perm u) (perm v) ↔ related u v)
    (hr : related ⟨0, by decide⟩ ⟨51, by decide⟩) :
    related ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  have hs0 : related ⟨0, by decide⟩ ⟨30, by decide⟩ := by
    have h0 : evalWord2958 [0, 2, 1, 0, 1, 2, 1, 0] ⟨0, by decide⟩ = ⟨30, by decide⟩ := by decide
    have h1 : evalWord2958 [0, 2, 1, 0, 1, 2, 1, 0] ⟨51, by decide⟩ = ⟨0, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [0, 2, 1, 0, 1, 2, 1, 0]) (evalWord2958_pres [0, 2, 1, 0, 1, 2, 1, 0]) ⟨0, by decide⟩ ⟨51, by decide⟩).mpr hr
    rw [h0, h1] at h2
    exact heq.symm h2
  have hs1 : related ⟨30, by decide⟩ ⟨1, by decide⟩ := by
    have h0 : evalWord2958 [0, 2, 1, 0, 0, 0, 2, 2] ⟨0, by decide⟩ = ⟨30, by decide⟩ := by decide
    have h1 : evalWord2958 [0, 2, 1, 0, 0, 0, 2, 2] ⟨51, by decide⟩ = ⟨1, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [0, 2, 1, 0, 0, 0, 2, 2]) (evalWord2958_pres [0, 2, 1, 0, 0, 0, 2, 2]) ⟨0, by decide⟩ ⟨51, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  exact heq.trans (hs0) hs1

private lemma bridge2958_58 (related : Fin 153 → Fin 153 → Prop)
    (heq : Equivalence related)
    (hinv : ∀ perm : Equiv.Perm (Fin 153),
      (∀ u v, arc2958 (perm u) (perm v) ↔ arc2958 u v) →
      ∀ u v, related (perm u) (perm v) ↔ related u v)
    (hr : related ⟨0, by decide⟩ ⟨58, by decide⟩) :
    related ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  have hs0 : related ⟨0, by decide⟩ ⟨58, by decide⟩ := by
    have h0 : evalWord2958 [] ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
    have h1 : evalWord2958 [] ⟨58, by decide⟩ = ⟨58, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 []) (evalWord2958_pres []) ⟨0, by decide⟩ ⟨58, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  have hs1 : related ⟨58, by decide⟩ ⟨24, by decide⟩ := by
    have h0 : evalWord2958 [0, 2, 1, 0] ⟨0, by decide⟩ = ⟨24, by decide⟩ := by decide
    have h1 : evalWord2958 [0, 2, 1, 0] ⟨58, by decide⟩ = ⟨58, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [0, 2, 1, 0]) (evalWord2958_pres [0, 2, 1, 0]) ⟨0, by decide⟩ ⟨58, by decide⟩).mpr hr
    rw [h0, h1] at h2
    exact heq.symm h2
  have hs2 : related ⟨24, by decide⟩ ⟨103, by decide⟩ := by
    have h0 : evalWord2958 [0, 2, 1, 0, 1] ⟨0, by decide⟩ = ⟨24, by decide⟩ := by decide
    have h1 : evalWord2958 [0, 2, 1, 0, 1] ⟨58, by decide⟩ = ⟨103, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [0, 2, 1, 0, 1]) (evalWord2958_pres [0, 2, 1, 0, 1]) ⟨0, by decide⟩ ⟨58, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  have hs3 : related ⟨103, by decide⟩ ⟨84, by decide⟩ := by
    have h0 : evalWord2958 [0, 2, 1, 0, 0, 0, 1, 0] ⟨0, by decide⟩ = ⟨84, by decide⟩ := by decide
    have h1 : evalWord2958 [0, 2, 1, 0, 0, 0, 1, 0] ⟨58, by decide⟩ = ⟨103, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [0, 2, 1, 0, 0, 0, 1, 0]) (evalWord2958_pres [0, 2, 1, 0, 0, 0, 1, 0]) ⟨0, by decide⟩ ⟨58, by decide⟩).mpr hr
    rw [h0, h1] at h2
    exact heq.symm h2
  have hs4 : related ⟨84, by decide⟩ ⟨88, by decide⟩ := by
    have h0 : evalWord2958 [1, 0, 2, 0, 1, 2, 0] ⟨0, by decide⟩ = ⟨84, by decide⟩ := by decide
    have h1 : evalWord2958 [1, 0, 2, 0, 1, 2, 0] ⟨58, by decide⟩ = ⟨88, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [1, 0, 2, 0, 1, 2, 0]) (evalWord2958_pres [1, 0, 2, 0, 1, 2, 0]) ⟨0, by decide⟩ ⟨58, by decide⟩).mpr hr
    rwa [h0, h1] at h2
  have hs5 : related ⟨88, by decide⟩ ⟨1, by decide⟩ := by
    have h0 : evalWord2958 [2, 1, 0, 0, 0, 0] ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
    have h1 : evalWord2958 [2, 1, 0, 0, 0, 0] ⟨58, by decide⟩ = ⟨88, by decide⟩ := by decide
    have h2 := (hinv (evalWord2958 [2, 1, 0, 0, 0, 0]) (evalWord2958_pres [2, 1, 0, 0, 0, 0]) ⟨0, by decide⟩ ⟨58, by decide⟩).mpr hr
    rw [h0, h1] at h2
    exact heq.symm h2
  exact heq.trans (heq.trans (heq.trans (heq.trans (heq.trans (hs0) hs1) hs2) hs3) hs4) hs5


private def treePar2958 (u : Fin 153) : Fin 153 :=
  (if u.val < 76 then (if u.val < 38 then (if u.val < 19 then (if u.val < 9 then (if u.val < 4 then (if u.val < 2 then (if u.val < 1 then ⟨0, by decide⟩ else ⟨0, by decide⟩) else (if u.val < 3 then ⟨8, by decide⟩ else ⟨0, by decide⟩)) else (if u.val < 6 then (if u.val < 5 then ⟨1, by decide⟩ else ⟨16, by decide⟩) else (if u.val < 7 then ⟨1, by decide⟩ else (if u.val < 8 then ⟨0, by decide⟩ else ⟨0, by decide⟩)))) else (if u.val < 14 then (if u.val < 11 then (if u.val < 10 then ⟨3, by decide⟩ else ⟨16, by decide⟩) else (if u.val < 12 then ⟨1, by decide⟩ else (if u.val < 13 then ⟨0, by decide⟩ else ⟨1, by decide⟩))) else (if u.val < 16 then (if u.val < 15 then ⟨0, by decide⟩ else ⟨0, by decide⟩) else (if u.val < 17 then ⟨0, by decide⟩ else (if u.val < 18 then ⟨1, by decide⟩ else ⟨32, by decide⟩))))) else (if u.val < 28 then (if u.val < 23 then (if u.val < 21 then (if u.val < 20 then ⟨65, by decide⟩ else ⟨32, by decide⟩) else (if u.val < 22 then ⟨16, by decide⟩ else ⟨16, by decide⟩)) else (if u.val < 25 then (if u.val < 24 then ⟨17, by decide⟩ else ⟨16, by decide⟩) else (if u.val < 26 then ⟨32, by decide⟩ else (if u.val < 27 then ⟨16, by decide⟩ else ⟨16, by decide⟩)))) else (if u.val < 33 then (if u.val < 30 then (if u.val < 29 then ⟨17, by decide⟩ else ⟨32, by decide⟩) else (if u.val < 31 then ⟨24, by decide⟩ else (if u.val < 32 then ⟨16, by decide⟩ else ⟨0, by decide⟩))) else (if u.val < 35 then (if u.val < 34 then ⟨47, by decide⟩ else ⟨1, by decide⟩) else (if u.val < 36 then ⟨1, by decide⟩ else (if u.val < 37 then ⟨47, by decide⟩ else ⟨1, by decide⟩)))))) else (if u.val < 57 then (if u.val < 47 then (if u.val < 42 then (if u.val < 40 then (if u.val < 39 then ⟨17, by decide⟩ else ⟨37, by decide⟩) else (if u.val < 41 then ⟨47, by decide⟩ else ⟨47, by decide⟩)) else (if u.val < 44 then (if u.val < 43 then ⟨1, by decide⟩ else ⟨17, by decide⟩) else (if u.val < 45 then ⟨1, by decide⟩ else (if u.val < 46 then ⟨1, by decide⟩ else ⟨42, by decide⟩)))) else (if u.val < 52 then (if u.val < 49 then (if u.val < 48 then ⟨0, by decide⟩ else ⟨74, by decide⟩) else (if u.val < 50 then ⟨4, by decide⟩ else (if u.val < 51 then ⟨88, by decide⟩ else ⟨6, by decide⟩))) else (if u.val < 54 then (if u.val < 53 then ⟨7, by decide⟩ else ⟨8, by decide⟩) else (if u.val < 55 then ⟨109, by decide⟩ else (if u.val < 56 then ⟨10, by decide⟩ else ⟨11, by decide⟩))))) else (if u.val < 66 then (if u.val < 61 then (if u.val < 59 then (if u.val < 58 then ⟨12, by decide⟩ else ⟨44, by decide⟩) else (if u.val < 60 then ⟨14, by decide⟩ else ⟨152, by decide⟩)) else (if u.val < 63 then (if u.val < 62 then ⟨74, by decide⟩ else ⟨74, by decide⟩) else (if u.val < 64 then ⟨74, by decide⟩ else (if u.val < 65 then ⟨3, by decide⟩ else ⟨116, by decide⟩)))) else (if u.val < 71 then (if u.val < 68 then (if u.val < 67 then ⟨34, by decide⟩ else ⟨3, by decide⟩) else (if u.val < 69 then ⟨3, by decide⟩ else (if u.val < 70 then ⟨74, by decide⟩ else ⟨74, by decide⟩))) else (if u.val < 73 then (if u.val < 72 then ⟨3, by decide⟩ else ⟨65, by decide⟩) else (if u.val < 74 then ⟨34, by decide⟩ else (if u.val < 75 then ⟨0, by decide⟩ else ⟨4, by decide⟩))))))) else (if u.val < 114 then (if u.val < 95 then (if u.val < 85 then (if u.val < 80 then (if u.val < 78 then (if u.val < 77 then ⟨6, by decide⟩ else ⟨7, by decide⟩) else (if u.val < 79 then ⟨124, by decide⟩ else ⟨35, by decide⟩)) else (if u.val < 82 then (if u.val < 81 then ⟨35, by decide⟩ else ⟨111, by decide⟩) else (if u.val < 83 then ⟨146, by decide⟩ else (if u.val < 84 then ⟨13, by decide⟩ else ⟨14, by decide⟩)))) else (if u.val < 90 then (if u.val < 87 then (if u.val < 86 then ⟨15, by decide⟩ else ⟨74, by decide⟩) else (if u.val < 88 then ⟨6, by decide⟩ else (if u.val < 89 then ⟨116, by decide⟩ else ⟨8, by decide⟩))) else (if u.val < 92 then (if u.val < 91 then ⟨88, by decide⟩ else ⟨88, by decide⟩) else (if u.val < 93 then ⟨42, by decide⟩ else (if u.val < 94 then ⟨12, by decide⟩ else ⟨13, by decide⟩))))) else (if u.val < 104 then (if u.val < 99 then (if u.val < 97 then (if u.val < 96 then ⟨151, by decide⟩ else ⟨15, by decide⟩) else (if u.val < 98 then ⟨116, by decide⟩ else ⟨116, by decide⟩)) else (if u.val < 101 then (if u.val < 100 then ⟨124, by decide⟩ else ⟨37, by decide⟩) else (if u.val < 102 then ⟨6, by decide⟩ else (if u.val < 103 then ⟨69, by decide⟩ else ⟨12, by decide⟩)))) else (if u.val < 109 then (if u.val < 106 then (if u.val < 105 then ⟨98, by decide⟩ else ⟨151, by decide⟩) else (if u.val < 107 then ⟨152, by decide⟩ else (if u.val < 108 then ⟨116, by decide⟩ else ⟨116, by decide⟩))) else (if u.val < 111 then (if u.val < 110 then ⟨116, by decide⟩ else ⟨7, by decide⟩) else (if u.val < 112 then ⟨116, by decide⟩ else (if u.val < 113 then ⟨115, by decide⟩ else ⟨7, by decide⟩)))))) else (if u.val < 133 then (if u.val < 123 then (if u.val < 118 then (if u.val < 116 then (if u.val < 115 then ⟨45, by decide⟩ else ⟨116, by decide⟩) else (if u.val < 117 then ⟨0, by decide⟩ else ⟨124, by decide⟩)) else (if u.val < 120 then (if u.val < 119 then ⟨124, by decide⟩ else ⟨8, by decide⟩) else (if u.val < 121 then ⟨8, by decide⟩ else (if u.val < 122 then ⟨8, by decide⟩ else ⟨45, by decide⟩)))) else (if u.val < 128 then (if u.val < 125 then (if u.val < 124 then ⟨141, by decide⟩ else ⟨0, by decide⟩) else (if u.val < 126 then ⟨131, by decide⟩ else (if u.val < 127 then ⟨11, by decide⟩ else ⟨12, by decide⟩))) else (if u.val < 130 then (if u.val < 129 then ⟨13, by decide⟩ else ⟨14, by decide⟩) else (if u.val < 131 then ⟨15, by decide⟩ else (if u.val < 132 then ⟨116, by decide⟩ else ⟨11, by decide⟩))))) else (if u.val < 143 then (if u.val < 138 then (if u.val < 135 then (if u.val < 134 then ⟨146, by decide⟩ else ⟨44, by decide⟩) else (if u.val < 136 then ⟨151, by decide⟩ else (if u.val < 137 then ⟨15, by decide⟩ else ⟨47, by decide⟩))) else (if u.val < 140 then (if u.val < 139 then ⟨146, by decide⟩ else ⟨42, by decide⟩) else (if u.val < 141 then ⟨14, by decide⟩ else (if u.val < 142 then ⟨152, by decide⟩ else ⟨116, by decide⟩)))) else (if u.val < 148 then (if u.val < 145 then (if u.val < 144 then ⟨146, by decide⟩ else ⟨151, by decide⟩) else (if u.val < 146 then ⟨115, by decide⟩ else (if u.val < 147 then ⟨0, by decide⟩ else ⟨151, by decide⟩))) else (if u.val < 150 then (if u.val < 149 then ⟨152, by decide⟩ else ⟨152, by decide⟩) else (if u.val < 151 then ⟨152, by decide⟩ else (if u.val < 152 then ⟨0, by decide⟩ else ⟨0, by decide⟩))))))))

private def treeWord2958 (u : Fin 153) : List (Fin 3) :=
  (if u.val < 76 then (if u.val < 38 then (if u.val < 19 then (if u.val < 9 then (if u.val < 4 then (if u.val < 2 then (if u.val < 1 then [] else []) else (if u.val < 3 then [1, 0, 0, 2, 0, 1] else [1, 2, 1])) else (if u.val < 6 then (if u.val < 5 then [0, 1, 0, 1, 2, 0, 2, 1] else [0, 1, 0, 2, 2]) else (if u.val < 7 then [0, 0, 1, 2, 0] else (if u.val < 8 then [1, 2, 2, 1] else [2, 2])))) else (if u.val < 14 then (if u.val < 11 then (if u.val < 10 then [0, 2, 0, 2, 1, 0, 0, 0] else [0, 1, 0, 1, 2, 1]) else (if u.val < 12 then [2, 1, 0, 0, 0, 0, 1] else (if u.val < 13 then [2, 2, 2] else [2, 2, 1, 0, 0, 1]))) else (if u.val < 16 then (if u.val < 15 then [2, 2, 2, 2] else [1, 0, 1, 2]) else (if u.val < 17 then [2] else (if u.val < 18 then [2, 2, 1, 0, 0] else [0]))))) else (if u.val < 28 then (if u.val < 23 then (if u.val < 21 then (if u.val < 20 then [0, 1, 0, 0, 2, 0] else [0, 1, 2, 1]) else (if u.val < 22 then [2, 2, 2, 2, 1, 0] else [1, 0, 2, 2, 2, 0])) else (if u.val < 25 then (if u.val < 24 then [0, 0, 1, 0, 2, 2, 2] else [0, 2, 1, 0, 1]) else (if u.val < 26 then [0, 2, 2] else (if u.val < 27 then [0, 1, 0, 2, 1] else [0, 1, 0, 2, 2, 1])))) else (if u.val < 33 then (if u.val < 30 then (if u.val < 29 then [0, 0, 1, 0] else [0, 2, 2, 2]) else (if u.val < 31 then [0, 1, 0, 0, 2, 1] else (if u.val < 32 then [0, 1, 0, 1] else [0, 1, 2]))) else (if u.val < 35 then (if u.val < 34 then [0, 0, 2] else [1, 0, 2, 0, 2, 2, 0]) else (if u.val < 36 then [0, 0, 1, 2, 0, 2, 1] else (if u.val < 37 then [1, 2, 1, 0] else [2, 1, 0, 0, 0, 0])))))) else (if u.val < 57 then (if u.val < 47 then (if u.val < 42 then (if u.val < 40 then (if u.val < 39 then [0, 1, 0, 2, 2, 2, 0] else [0, 0, 1, 0, 2, 0, 2, 1]) else (if u.val < 41 then [0, 0, 1, 2, 2, 1] else [0, 0, 2, 2])) else (if u.val < 44 then (if u.val < 43 then [2, 2, 2, 1, 0] else [0, 0, 1, 0, 2, 2, 1]) else (if u.val < 45 then [1, 2, 0, 2, 2, 2, 0] else (if u.val < 46 then [0, 1, 0, 1, 2, 0] else [0, 0, 2, 1, 0, 0, 0, 1])))) else (if u.val < 52 then (if u.val < 49 then (if u.val < 48 then [2, 2, 1] else [2, 2, 0, 2, 2, 2, 0]) else (if u.val < 50 then [1, 0, 2, 0] else (if u.val < 51 then [0, 2, 0, 2, 0, 1, 0, 0, 1] else [0, 0, 0, 1, 0, 0, 0, 0]))) else (if u.val < 54 then (if u.val < 53 then [1, 0, 0, 2, 2] else [1, 2, 2, 2, 0]) else (if u.val < 55 then [0, 2, 0, 2, 2, 0, 1, 0] else (if u.val < 56 then [0, 0, 0, 2, 1, 0] else [1, 0, 1, 2, 1, 0, 0, 0]))))) else (if u.val < 66 then (if u.val < 61 then (if u.val < 59 then (if u.val < 58 then [1, 2, 2, 0, 2, 2] else [0, 0, 1, 0, 0, 2, 0, 2, 0]) else (if u.val < 60 then [1, 2, 0, 1, 2, 1] else [1, 0, 1, 0, 2, 1])) else (if u.val < 63 then (if u.val < 62 then [1, 2, 1, 0, 0, 1] else [0, 0, 0, 0, 2]) else (if u.val < 64 then [0, 0, 0, 0] else (if u.val < 65 then [2, 2, 1, 0] else [0, 2, 0, 2, 2, 0])))) else (if u.val < 71 then (if u.val < 68 then (if u.val < 67 then [0, 0, 2, 1, 0, 0, 0, 0] else [1, 0, 0, 0, 0, 2]) else (if u.val < 69 then [2, 2, 1, 0, 1, 2, 1] else (if u.val < 70 then [1, 2, 2, 1, 0] else [0, 0, 0, 0, 2, 2]))) else (if u.val < 73 then (if u.val < 72 then [1, 0, 0, 0, 0] else [1, 0, 0, 2, 1, 0, 0, 0, 0]) else (if u.val < 74 then [2, 2, 1, 0, 0, 1, 0] else (if u.val < 75 then [2, 1] else [2, 1, 0, 0, 0, 0, 0]))))))) else (if u.val < 114 then (if u.val < 95 then (if u.val < 85 then (if u.val < 80 then (if u.val < 78 then (if u.val < 77 then [2, 0, 2, 0, 2, 1, 0] else [2, 1, 0, 1, 2, 1]) else (if u.val < 79 then [2, 0, 2, 2] else [1, 0, 0, 0, 0, 0, 1, 0, 2, 0])) else (if u.val < 82 then (if u.val < 81 then [0, 1, 0, 0, 0, 0, 0, 1, 0] else [0, 2, 1, 0, 0, 1, 0, 0]) else (if u.val < 83 then [2, 2, 0] else (if u.val < 84 then [2, 1, 0, 0, 0] else [1, 2, 0])))) else (if u.val < 90 then (if u.val < 87 then (if u.val < 86 then [1, 0, 2, 2] else [0, 1, 2, 1, 0, 0, 1]) else (if u.val < 88 then [2, 2, 1, 0, 0, 0, 2, 2] else (if u.val < 89 then [2, 0, 2, 2, 2, 0] else [2, 0, 1, 0, 2, 2, 1]))) else (if u.val < 92 then (if u.val < 91 then [0, 2, 0, 2, 0, 2, 1, 0, 1] else [2, 2, 0, 2, 0, 1, 0, 0, 0]) else (if u.val < 93 then [1, 2, 0, 2, 2, 0, 1, 0, 0, 1] else (if u.val < 94 then [1, 0, 0, 0, 0, 2, 0] else [2, 1, 0, 1, 2, 1, 0]))))) else (if u.val < 104 then (if u.val < 99 then (if u.val < 97 then (if u.val < 96 then [1, 2, 0, 1, 0, 2, 1] else [1, 0, 2, 2, 2]) else (if u.val < 98 then [0, 2, 0, 2, 0, 1] else [1, 2, 2, 2, 1, 0])) else (if u.val < 101 then (if u.val < 100 then [2, 0, 2, 2, 2] else [0, 0, 1, 0, 2, 0, 2]) else (if u.val < 102 then [2, 2, 1, 0, 0, 0] else (if u.val < 103 then [0, 0, 0, 0, 1, 0, 0, 2, 2] else [2, 2, 0, 1, 0, 2, 1])))) else (if u.val < 109 then (if u.val < 106 then (if u.val < 105 then [2, 0, 2, 2, 0, 1, 0, 0, 1] else [0, 0, 2, 2, 0]) else (if u.val < 107 then [1, 0, 1, 0, 2, 2, 1] else (if u.val < 108 then [2, 0, 2, 2, 0, 1] else [2, 1, 0, 1, 0, 1]))) else (if u.val < 111 then (if u.val < 110 then [2, 1, 0, 1, 0, 2, 1] else [1, 0, 0, 2]) else (if u.val < 112 then [1, 2, 1, 0, 0, 0, 0] else (if u.val < 113 then [2, 1, 0, 1, 0, 0, 2, 1] else [2, 1, 0])))))) else (if u.val < 133 then (if u.val < 123 then (if u.val < 118 then (if u.val < 116 then (if u.val < 115 then [1, 2, 0, 1, 2, 0, 2, 1] else [1, 2, 2, 1, 0, 0]) else (if u.val < 117 then [1] else [2, 0])) else (if u.val < 120 then (if u.val < 119 then [2, 0, 1, 2, 1] else [1, 0, 0, 2, 2, 0]) else (if u.val < 121 then [2, 0, 2, 1, 0, 1] else (if u.val < 122 then [2, 0, 1, 0, 2, 1] else [0, 1, 0, 0, 1, 0, 0, 0, 0])))) else (if u.val < 128 then (if u.val < 125 then (if u.val < 124 then [2, 0, 2, 1, 0, 1, 2, 1, 0] else [2, 0, 1, 2]) else (if u.val < 126 then [0, 2, 0] else (if u.val < 127 then [1, 2, 0, 2, 2, 0, 2] else [1, 2, 2, 0]))) else (if u.val < 130 then (if u.val < 129 then [0, 2, 0, 2, 1, 0] else [1, 2, 0, 2, 2]) else (if u.val < 131 then [1, 0, 1, 2, 1] else (if u.val < 132 then [0, 2, 0, 1, 2, 2, 2] else [1, 2, 0, 2, 2, 0]))))) else (if u.val < 143 then (if u.val < 138 then (if u.val < 135 then (if u.val < 134 then [2, 2, 0, 2, 2] else [0, 0, 0, 1, 0, 2, 2, 1, 0, 0]) else (if u.val < 136 then [2, 2, 2, 0] else (if u.val < 137 then [1, 0] else [0, 0, 2, 0, 1, 2]))) else (if u.val < 140 then (if u.val < 139 then [2, 2, 0, 2, 2, 2] else [0, 0, 1, 0, 0, 0, 0, 0]) else (if u.val < 141 then [1, 2, 0, 2, 2, 2] else (if u.val < 142 then [0, 2, 2, 2, 0] else [2, 1, 0, 1, 0])))) else (if u.val < 148 then (if u.val < 145 then (if u.val < 144 then [0, 0, 0, 0, 2, 0] else [2, 2, 2, 0, 2]) else (if u.val < 146 then [1, 0, 0, 1, 0] else (if u.val < 147 then [1, 2, 2, 2] else [2, 2, 2, 0, 2, 2]))) else (if u.val < 150 then (if u.val < 149 then [2, 2, 2, 2, 0] else [0, 2, 2, 0, 1]) else (if u.val < 151 then [1, 0, 2, 1, 0, 1] else (if u.val < 152 then [1, 2, 2] else [1, 2]))))))))

private def treeFlip2958 (u : Fin 153) : Bool :=
  (if u.val < 76 then (if u.val < 38 then (if u.val < 19 then (if u.val < 9 then (if u.val < 4 then (if u.val < 2 then (if u.val < 1 then false else false) else (if u.val < 3 then true else false)) else (if u.val < 6 then (if u.val < 5 then false else false) else (if u.val < 7 then false else (if u.val < 8 then false else false)))) else (if u.val < 14 then (if u.val < 11 then (if u.val < 10 then true else false) else (if u.val < 12 then false else (if u.val < 13 then false else false))) else (if u.val < 16 then (if u.val < 15 then false else true) else (if u.val < 17 then false else (if u.val < 18 then false else false))))) else (if u.val < 28 then (if u.val < 23 then (if u.val < 21 then (if u.val < 20 then true else false) else (if u.val < 22 then false else false)) else (if u.val < 25 then (if u.val < 24 then false else true) else (if u.val < 26 then false else (if u.val < 27 then false else false)))) else (if u.val < 33 then (if u.val < 30 then (if u.val < 29 then false else false) else (if u.val < 31 then false else (if u.val < 32 then false else true))) else (if u.val < 35 then (if u.val < 34 then false else false) else (if u.val < 36 then false else (if u.val < 37 then false else false)))))) else (if u.val < 57 then (if u.val < 47 then (if u.val < 42 then (if u.val < 40 then (if u.val < 39 then false else false) else (if u.val < 41 then false else false)) else (if u.val < 44 then (if u.val < 43 then false else false) else (if u.val < 45 then false else (if u.val < 46 then false else true)))) else (if u.val < 52 then (if u.val < 49 then (if u.val < 48 then false else false) else (if u.val < 50 then false else (if u.val < 51 then false else true))) else (if u.val < 54 then (if u.val < 53 then false else false) else (if u.val < 55 then false else (if u.val < 56 then true else false))))) else (if u.val < 66 then (if u.val < 61 then (if u.val < 59 then (if u.val < 58 then false else false) else (if u.val < 60 then false else false)) else (if u.val < 63 then (if u.val < 62 then false else false) else (if u.val < 64 then false else (if u.val < 65 then false else false)))) else (if u.val < 71 then (if u.val < 68 then (if u.val < 67 then false else false) else (if u.val < 69 then false else (if u.val < 70 then false else false))) else (if u.val < 73 then (if u.val < 72 then false else false) else (if u.val < 74 then false else (if u.val < 75 then false else false))))))) else (if u.val < 114 then (if u.val < 95 then (if u.val < 85 then (if u.val < 80 then (if u.val < 78 then (if u.val < 77 then true else false) else (if u.val < 79 then false else true)) else (if u.val < 82 then (if u.val < 81 then true else true) else (if u.val < 83 then false else (if u.val < 84 then false else false)))) else (if u.val < 90 then (if u.val < 87 then (if u.val < 86 then false else true) else (if u.val < 88 then false else (if u.val < 89 then false else false))) else (if u.val < 92 then (if u.val < 91 then false else true) else (if u.val < 93 then false else (if u.val < 94 then false else false))))) else (if u.val < 104 then (if u.val < 99 then (if u.val < 97 then (if u.val < 96 then false else false) else (if u.val < 98 then true else false)) else (if u.val < 101 then (if u.val < 100 then false else false) else (if u.val < 102 then false else (if u.val < 103 then false else false)))) else (if u.val < 109 then (if u.val < 106 then (if u.val < 105 then false else false) else (if u.val < 107 then false else (if u.val < 108 then true else false))) else (if u.val < 111 then (if u.val < 110 then false else false) else (if u.val < 112 then false else (if u.val < 113 then false else false)))))) else (if u.val < 133 then (if u.val < 123 then (if u.val < 118 then (if u.val < 116 then (if u.val < 115 then false else false) else (if u.val < 117 then false else false)) else (if u.val < 120 then (if u.val < 119 then false else false) else (if u.val < 121 then true else (if u.val < 122 then false else true)))) else (if u.val < 128 then (if u.val < 125 then (if u.val < 124 then true else true) else (if u.val < 126 then false else (if u.val < 127 then false else false))) else (if u.val < 130 then (if u.val < 129 then true else false) else (if u.val < 131 then false else (if u.val < 132 then true else false))))) else (if u.val < 143 then (if u.val < 138 then (if u.val < 135 then (if u.val < 134 then false else false) else (if u.val < 136 then false else (if u.val < 137 then false else true))) else (if u.val < 140 then (if u.val < 139 then false else false) else (if u.val < 141 then false else (if u.val < 142 then false else false)))) else (if u.val < 148 then (if u.val < 145 then (if u.val < 144 then false else false) else (if u.val < 146 then false else (if u.val < 147 then false else false))) else (if u.val < 150 then (if u.val < 149 then false else true) else (if u.val < 151 then true else (if u.val < 152 then false else false))))))))

private def treeDist2958 (u : Fin 153) : Nat :=
  (if u.val < 76 then (if u.val < 38 then (if u.val < 19 then (if u.val < 9 then (if u.val < 4 then (if u.val < 2 then (if u.val < 1 then 0 else 1) else (if u.val < 3 then 2 else 1)) else (if u.val < 6 then (if u.val < 5 then 2 else 2) else (if u.val < 7 then 2 else (if u.val < 8 then 1 else 1)))) else (if u.val < 14 then (if u.val < 11 then (if u.val < 10 then 2 else 2) else (if u.val < 12 then 2 else (if u.val < 13 then 1 else 2))) else (if u.val < 16 then (if u.val < 15 then 1 else 1) else (if u.val < 17 then 1 else (if u.val < 18 then 2 else 2))))) else (if u.val < 28 then (if u.val < 23 then (if u.val < 21 then (if u.val < 20 then 3 else 2) else (if u.val < 22 then 2 else 2)) else (if u.val < 25 then (if u.val < 24 then 3 else 2) else (if u.val < 26 then 2 else (if u.val < 27 then 2 else 2)))) else (if u.val < 33 then (if u.val < 30 then (if u.val < 29 then 3 else 2) else (if u.val < 31 then 3 else (if u.val < 32 then 2 else 1))) else (if u.val < 35 then (if u.val < 34 then 2 else 2) else (if u.val < 36 then 2 else (if u.val < 37 then 2 else 2)))))) else (if u.val < 57 then (if u.val < 47 then (if u.val < 42 then (if u.val < 40 then (if u.val < 39 then 3 else 3) else (if u.val < 41 then 2 else 2)) else (if u.val < 44 then (if u.val < 43 then 2 else 3) else (if u.val < 45 then 2 else (if u.val < 46 then 2 else 3)))) else (if u.val < 52 then (if u.val < 49 then (if u.val < 48 then 1 else 2) else (if u.val < 50 then 3 else (if u.val < 51 then 3 else 3))) else (if u.val < 54 then (if u.val < 53 then 2 else 2) else (if u.val < 55 then 3 else (if u.val < 56 then 3 else 3))))) else (if u.val < 66 then (if u.val < 61 then (if u.val < 59 then (if u.val < 58 then 2 else 3) else (if u.val < 60 then 2 else 2)) else (if u.val < 63 then (if u.val < 62 then 2 else 2) else (if u.val < 64 then 2 else (if u.val < 65 then 2 else 2)))) else (if u.val < 71 then (if u.val < 68 then (if u.val < 67 then 3 else 2) else (if u.val < 69 then 2 else (if u.val < 70 then 2 else 2))) else (if u.val < 73 then (if u.val < 72 then 2 else 3) else (if u.val < 74 then 3 else (if u.val < 75 then 1 else 3))))))) else (if u.val < 114 then (if u.val < 95 then (if u.val < 85 then (if u.val < 80 then (if u.val < 78 then (if u.val < 77 then 3 else 2) else (if u.val < 79 then 2 else 3)) else (if u.val < 82 then (if u.val < 81 then 3 else 3) else (if u.val < 83 then 2 else (if u.val < 84 then 3 else 2)))) else (if u.val < 90 then (if u.val < 87 then (if u.val < 86 then 2 else 2) else (if u.val < 88 then 3 else (if u.val < 89 then 2 else 2))) else (if u.val < 92 then (if u.val < 91 then 3 else 3) else (if u.val < 93 then 3 else (if u.val < 94 then 2 else 3))))) else (if u.val < 104 then (if u.val < 99 then (if u.val < 97 then (if u.val < 96 then 2 else 2) else (if u.val < 98 then 2 else 2)) else (if u.val < 101 then (if u.val < 100 then 2 else 3) else (if u.val < 102 then 3 else (if u.val < 103 then 3 else 2)))) else (if u.val < 109 then (if u.val < 106 then (if u.val < 105 then 3 else 2) else (if u.val < 107 then 2 else (if u.val < 108 then 2 else 2))) else (if u.val < 111 then (if u.val < 110 then 2 else 2) else (if u.val < 112 then 2 else (if u.val < 113 then 3 else 2)))))) else (if u.val < 133 then (if u.val < 123 then (if u.val < 118 then (if u.val < 116 then (if u.val < 115 then 3 else 2) else (if u.val < 117 then 1 else 2)) else (if u.val < 120 then (if u.val < 119 then 2 else 2) else (if u.val < 121 then 2 else (if u.val < 122 then 2 else 3)))) else (if u.val < 128 then (if u.val < 125 then (if u.val < 124 then 3 else 1) else (if u.val < 126 then 3 else (if u.val < 127 then 3 else 2))) else (if u.val < 130 then (if u.val < 129 then 3 else 2) else (if u.val < 131 then 2 else (if u.val < 132 then 2 else 3))))) else (if u.val < 143 then (if u.val < 138 then (if u.val < 135 then (if u.val < 134 then 2 else 3) else (if u.val < 136 then 2 else (if u.val < 137 then 2 else 2))) else (if u.val < 140 then (if u.val < 139 then 2 else 3) else (if u.val < 141 then 2 else (if u.val < 142 then 2 else 2)))) else (if u.val < 148 then (if u.val < 145 then (if u.val < 144 then 2 else 2) else (if u.val < 146 then 3 else (if u.val < 147 then 1 else 2))) else (if u.val < 150 then (if u.val < 149 then 2 else 2) else (if u.val < 151 then 2 else (if u.val < 152 then 1 else 1))))))))

private lemma tree_edge_spec : ∀ u : Fin 153, u ≠ ⟨0, by decide⟩ →
    treeDist2958 (treePar2958 u) < treeDist2958 u ∧
    (if treeFlip2958 u then
      evalWord2958 (treeWord2958 u) ⟨0, by decide⟩ = u ∧
      evalWord2958 (treeWord2958 u) ⟨1, by decide⟩ = treePar2958 u
    else
      evalWord2958 (treeWord2958 u) ⟨0, by decide⟩ = treePar2958 u ∧
      evalWord2958 (treeWord2958 u) ⟨1, by decide⟩ = u) :=
  forall_fin153_of_check _ (by decide)

private lemma tree_dist_le3 : ∀ u : Fin 153, treeDist2958 u ≤ 3 :=
  forall_fin153_of_check _ (by decide)

private lemma tree_dist0_eq : ∀ u : Fin 153, treeDist2958 u = 0 → u = ⟨0, by decide⟩ :=
  forall_fin153_of_check _ (by decide)

private lemma base_implies_all (related : Fin 153 → Fin 153 → Prop)
    (heq : Equivalence related)
    (hinv : ∀ perm : Equiv.Perm (Fin 153),
      (∀ u v, arc2958 (perm u) (perm v) ↔ arc2958 u v) →
      ∀ u v, related (perm u) (perm v) ↔ related u v)
    (hbase : related ⟨0, by decide⟩ ⟨1, by decide⟩) :
    ∀ u : Fin 153, related ⟨0, by decide⟩ u := by
  have hstep : ∀ d : ℕ, ∀ u : Fin 153, treeDist2958 u ≤ d → related ⟨0, by decide⟩ u := by
    intro d
    induction d with
    | zero =>
      intro u hu
      have h0 : u = ⟨0, by decide⟩ := tree_dist0_eq u (Nat.eq_zero_of_le_zero hu)
      rw [h0]
      exact heq.refl _
    | succ d ih =>
      intro u hu
      by_cases h0 : u = ⟨0, by decide⟩
      · rw [h0]; exact heq.refl _
      · have hspec := tree_edge_spec u h0
        have hpar : related ⟨0, by decide⟩ (treePar2958 u) :=
          ih (treePar2958 u) (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le hspec.1 hu))
        have hedge : related (treePar2958 u) u := by
          have htw := (hinv (evalWord2958 (treeWord2958 u)) (evalWord2958_pres _)
            ⟨0, by decide⟩ ⟨1, by decide⟩).mpr hbase
          cases hf : treeFlip2958 u
          · have h2 := hspec.2
            simp only [hf, Bool.false_eq_true, ↓reduceIte] at h2
            rwa [h2.1, h2.2] at htw
          · have h2 := hspec.2
            simp only [hf, ↓reduceIte] at h2
            rw [h2.1, h2.2] at htw
            exact heq.symm htw
        exact heq.trans hpar hedge
  intro u
  exact hstep 3 u (tree_dist_le3 u)

private def jVec2958 (u : Fin 153) : Int :=
  (if u.val < 76 then (if u.val < 38 then (if u.val < 19 then (if u.val < 9 then (if u.val < 4 then (if u.val < 2 then (if u.val < 1 then -1 else -1) else (if u.val < 3 then -1 else -1)) else (if u.val < 6 then (if u.val < 5 then -1 else -1) else (if u.val < 7 then -1 else (if u.val < 8 then -1 else -1)))) else (if u.val < 14 then (if u.val < 11 then (if u.val < 10 then -1 else -1) else (if u.val < 12 then -1 else (if u.val < 13 then -1 else -1))) else (if u.val < 16 then (if u.val < 15 then -1 else -1) else (if u.val < 17 then 0 else (if u.val < 18 then 1 else 1))))) else (if u.val < 28 then (if u.val < 23 then (if u.val < 21 then (if u.val < 20 then 1 else 1) else (if u.val < 22 then 1 else 1)) else (if u.val < 25 then (if u.val < 24 then 1 else 1) else (if u.val < 26 then 1 else (if u.val < 27 then 1 else 1)))) else (if u.val < 33 then (if u.val < 30 then (if u.val < 29 then 1 else 1) else (if u.val < 31 then 1 else (if u.val < 32 then 1 else 1))) else (if u.val < 35 then (if u.val < 34 then 0 else 0) else (if u.val < 36 then 0 else (if u.val < 37 then 0 else 0)))))) else (if u.val < 57 then (if u.val < 47 then (if u.val < 42 then (if u.val < 40 then (if u.val < 39 then 0 else 0) else (if u.val < 41 then 0 else 0)) else (if u.val < 44 then (if u.val < 43 then 0 else 0) else (if u.val < 45 then 0 else (if u.val < 46 then 0 else 0)))) else (if u.val < 52 then (if u.val < 49 then (if u.val < 48 then 0 else 0) else (if u.val < 50 then 0 else (if u.val < 51 then 0 else 0))) else (if u.val < 54 then (if u.val < 53 then 0 else 0) else (if u.val < 55 then 0 else (if u.val < 56 then 0 else 0))))) else (if u.val < 66 then (if u.val < 61 then (if u.val < 59 then (if u.val < 58 then 0 else 0) else (if u.val < 60 then 0 else 0)) else (if u.val < 63 then (if u.val < 62 then 0 else 0) else (if u.val < 64 then 0 else (if u.val < 65 then 0 else 0)))) else (if u.val < 71 then (if u.val < 68 then (if u.val < 67 then 0 else 0) else (if u.val < 69 then 0 else (if u.val < 70 then 0 else 0))) else (if u.val < 73 then (if u.val < 72 then 0 else 0) else (if u.val < 74 then 0 else (if u.val < 75 then 0 else 0))))))) else (if u.val < 114 then (if u.val < 95 then (if u.val < 85 then (if u.val < 80 then (if u.val < 78 then (if u.val < 77 then 0 else 0) else (if u.val < 79 then 0 else 0)) else (if u.val < 82 then (if u.val < 81 then 0 else 0) else (if u.val < 83 then 0 else (if u.val < 84 then 0 else 0)))) else (if u.val < 90 then (if u.val < 87 then (if u.val < 86 then 0 else 0) else (if u.val < 88 then 0 else (if u.val < 89 then 0 else 0))) else (if u.val < 92 then (if u.val < 91 then 0 else 0) else (if u.val < 93 then 0 else (if u.val < 94 then 0 else 0))))) else (if u.val < 104 then (if u.val < 99 then (if u.val < 97 then (if u.val < 96 then 0 else 0) else (if u.val < 98 then 0 else 0)) else (if u.val < 101 then (if u.val < 100 then 0 else 0) else (if u.val < 102 then 0 else (if u.val < 103 then 0 else 0)))) else (if u.val < 109 then (if u.val < 106 then (if u.val < 105 then 0 else 0) else (if u.val < 107 then 0 else (if u.val < 108 then 0 else 0))) else (if u.val < 111 then (if u.val < 110 then 0 else 0) else (if u.val < 112 then 0 else (if u.val < 113 then 0 else 0)))))) else (if u.val < 133 then (if u.val < 123 then (if u.val < 118 then (if u.val < 116 then (if u.val < 115 then 0 else 0) else (if u.val < 117 then 0 else 0)) else (if u.val < 120 then (if u.val < 119 then 0 else 0) else (if u.val < 121 then 0 else (if u.val < 122 then 0 else 0)))) else (if u.val < 128 then (if u.val < 125 then (if u.val < 124 then 0 else 0) else (if u.val < 126 then 0 else (if u.val < 127 then 0 else 0))) else (if u.val < 130 then (if u.val < 129 then 0 else 0) else (if u.val < 131 then 0 else (if u.val < 132 then 0 else 0))))) else (if u.val < 143 then (if u.val < 138 then (if u.val < 135 then (if u.val < 134 then 0 else 0) else (if u.val < 136 then 0 else (if u.val < 137 then 0 else 0))) else (if u.val < 140 then (if u.val < 139 then 0 else 0) else (if u.val < 141 then 0 else (if u.val < 142 then 0 else 0)))) else (if u.val < 148 then (if u.val < 145 then (if u.val < 144 then 0 else 0) else (if u.val < 146 then 0 else (if u.val < 147 then 0 else 0))) else (if u.val < 150 then (if u.val < 149 then 0 else 0) else (if u.val < 151 then 0 else (if u.val < 152 then 0 else 0))))))))

private def avVec2958 (u : Fin 153) : Int :=
  (if u.val < 76 then (if u.val < 38 then (if u.val < 19 then (if u.val < 9 then (if u.val < 4 then (if u.val < 2 then (if u.val < 1 then 4 else 4) else (if u.val < 3 then 2 else 2)) else (if u.val < 6 then (if u.val < 5 then 2 else 4) else (if u.val < 7 then 4 else (if u.val < 8 then 2 else 4)))) else (if u.val < 14 then (if u.val < 11 then (if u.val < 10 then 2 else 4) else (if u.val < 12 then 4 else (if u.val < 13 then 2 else 2))) else (if u.val < 16 then (if u.val < 15 then 2 else 4) else (if u.val < 17 then 0 else (if u.val < 18 then -4 else -2))))) else (if u.val < 28 then (if u.val < 23 then (if u.val < 21 then (if u.val < 20 then -2 else -2) else (if u.val < 22 then -4 else -4)) else (if u.val < 25 then (if u.val < 24 then -2 else -4) else (if u.val < 26 then -2 else (if u.val < 27 then -4 else -4)))) else (if u.val < 33 then (if u.val < 30 then (if u.val < 29 then -2 else -2) else (if u.val < 31 then -2 else (if u.val < 32 then -4 else -4))) else (if u.val < 35 then (if u.val < 34 then 2 else -2) else (if u.val < 36 then -2 else (if u.val < 37 then 0 else 0)))))) else (if u.val < 57 then (if u.val < 47 then (if u.val < 42 then (if u.val < 40 then (if u.val < 39 then 2 else 0) else (if u.val < 41 then 2 else 0)) else (if u.val < 44 then (if u.val < 43 then 0 else 2) else (if u.val < 45 then -2 else (if u.val < 46 then -2 else 0)))) else (if u.val < 52 then (if u.val < 49 then (if u.val < 48 then 0 else 0) else (if u.val < 50 then 0 else (if u.val < 51 then 2 else -2))) else (if u.val < 54 then (if u.val < 53 then 0 else -2) else (if u.val < 55 then 0 else (if u.val < 56 then -2 else -2))))) else (if u.val < 66 then (if u.val < 61 then (if u.val < 59 then (if u.val < 58 then 0 else 0) else (if u.val < 60 then 0 else 2)) else (if u.val < 63 then (if u.val < 62 then 2 else 0) else (if u.val < 64 then 2 else (if u.val < 65 then -2 else 0)))) else (if u.val < 71 then (if u.val < 68 then (if u.val < 67 then 2 else 0) else (if u.val < 69 then -2 else (if u.val < 70 then 2 else 0))) else (if u.val < 73 then (if u.val < 72 then 0 else 0) else (if u.val < 74 then 2 else (if u.val < 75 then -2 else -2))))))) else (if u.val < 114 then (if u.val < 95 then (if u.val < 85 then (if u.val < 80 then (if u.val < 78 then (if u.val < 77 then -2 else 0) else (if u.val < 79 then 2 else 0)) else (if u.val < 82 then (if u.val < 81 then 2 else 2) else (if u.val < 83 then 0 else (if u.val < 84 then 0 else 0)))) else (if u.val < 90 then (if u.val < 87 then (if u.val < 86 then -2 else 2) else (if u.val < 88 then 0 else (if u.val < 89 then 2 else 0))) else (if u.val < 92 then (if u.val < 91 then -2 else 0) else (if u.val < 93 then 0 else (if u.val < 94 then -2 else -2))))) else (if u.val < 104 then (if u.val < 99 then (if u.val < 97 then (if u.val < 96 then 2 else 0) else (if u.val < 98 then 0 else 2)) else (if u.val < 101 then (if u.val < 100 then 0 else 2) else (if u.val < 102 then 0 else (if u.val < 103 then 0 else -2)))) else (if u.val < 109 then (if u.val < 106 then (if u.val < 105 then 2 else 2) else (if u.val < 107 then 0 else (if u.val < 108 then 0 else -2))) else (if u.val < 111 then (if u.val < 110 then 0 else -2) else (if u.val < 112 then 2 else (if u.val < 113 then 0 else 0)))))) else (if u.val < 133 then (if u.val < 123 then (if u.val < 118 then (if u.val < 116 then (if u.val < 115 then 0 else -2) else (if u.val < 117 then -2 else 2)) else (if u.val < 120 then (if u.val < 119 then 0 else 0) else (if u.val < 121 then -2 else (if u.val < 122 then -2 else 2)))) else (if u.val < 128 then (if u.val < 125 then (if u.val < 124 then 0 else 0) else (if u.val < 126 then -2 else (if u.val < 127 then -2 else 0))) else (if u.val < 130 then (if u.val < 129 then 0 else 0) else (if u.val < 131 then -2 else (if u.val < 132 then 2 else 0))))) else (if u.val < 143 then (if u.val < 138 then (if u.val < 135 then (if u.val < 134 then 2 else 2) else (if u.val < 136 then 2 else (if u.val < 137 then 0 else 0))) else (if u.val < 140 then (if u.val < 139 then 2 else -2) else (if u.val < 141 then -2 else (if u.val < 142 then 0 else 0)))) else (if u.val < 148 then (if u.val < 145 then (if u.val < 144 then 0 else 0) else (if u.val < 146 then 2 else (if u.val < 147 then -2 else 0))) else (if u.val < 150 then (if u.val < 149 then 2 else 2) else (if u.val < 151 then -2 else (if u.val < 152 then -2 else 0))))))))

private def mulA2958Fast (x : Fin 153 → ℤ) (u : Fin 153) : ℤ :=
  sumPow2_2958 (fun k => if hk : k < 153 then (if (adjMask2958 u).testBit k then x ⟨k, hk⟩ else 0) else 0) 8 0

private lemma mulA2958_eq_fast (x : Fin 153 → ℤ) (u : Fin 153) :
    (Finset.univ.sum fun v : Fin 153 => if arc2958 u v then x v else 0) = mulA2958Fast x u := by
  rw [fin153_sum_eq_sumPow2]
  rfl

private lemma avVec_eq : ∀ u : Fin 153, mulA2958Fast jVec2958 u = avVec2958 u :=
  forall_fin153_of_check _ (by decide)

private lemma avVec_ne : avVec2958 ⟨0, by decide⟩ ≠ 0 := by
  decide

private lemma a2Vec_zero : ∀ u : Fin 153, mulA2958Fast avVec2958 u = 0 :=
  forall_fin153_of_check _ (by decide)

private lemma stabRep_mem : ∀ x : Fin 153, x ≠ ⟨0, by decide⟩ →
    stabRep2958 x ∈ ({⟨1, by decide⟩, ⟨2, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨31, by decide⟩, ⟨49, by decide⟩, ⟨50, by decide⟩, ⟨51, by decide⟩, ⟨58, by decide⟩} : Finset (Fin 153)) :=
  forall_fin153_of_check _ (by decide)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨153, by decide, arc2958, arc2958_irrefl, ?_, ?_, ?_⟩
  · intro u v
    refine ⟨(evalWord2958 (wordFrom0_2958 u)).symm.trans (evalWord2958 (wordFrom0_2958 v)), ?_, ?_⟩
    · intro x y
      simp only [Equiv.trans_apply]
      rw [evalWord2958_pres]
      have hsymm : ∀ a b, arc2958 ((evalWord2958 (wordFrom0_2958 u)).symm a)
          ((evalWord2958 (wordFrom0_2958 u)).symm b) ↔ arc2958 a b := by
        intro a b
        have h := evalWord2958_pres (wordFrom0_2958 u)
          ((evalWord2958 (wordFrom0_2958 u)).symm a)
          ((evalWord2958 (wordFrom0_2958 u)).symm b)
        simpa using h.symm
      exact hsymm x y
    · simp only [Equiv.trans_apply]
      have hu : (evalWord2958 (wordFrom0_2958 u)).symm u = ⟨0, by decide⟩ := by
        rw [Equiv.symm_apply_eq]
        exact (wordFrom0_spec u).symm
      rw [hu, wordFrom0_spec]
  · intro related heq hinv
    by_cases htriv : ∀ u v, related u v ↔ u = v
    · exact Or.inl htriv
    · right
      have hex : ∃ u v : Fin 153, u ≠ v ∧ related u v := by
        by_contra hnone
        apply htriv
        intro u v
        constructor
        · intro hrel
          by_contra hne
          exact hnone ⟨u, v, hne, hrel⟩
        · rintro rfl
          exact heq.refl u
      rcases hex with ⟨u, v, huv, hrel⟩
      set p := (evalWord2958 (wordFrom0_2958 u)).symm
      have hp_pres : ∀ a b, arc2958 (p a) (p b) ↔ arc2958 a b := by
        intro a b
        have h := evalWord2958_pres (wordFrom0_2958 u) (p a) (p b)
        simpa [p] using h.symm
      have hp_u : p u = ⟨0, by decide⟩ := by
        dsimp [p]
        rw [Equiv.symm_apply_eq]
        exact (wordFrom0_spec u).symm
      have hrel0 : related ⟨0, by decide⟩ (p v) := by
        rw [← hp_u]
        exact (hinv p hp_pres u v).mpr hrel
      have hpv_ne : p v ≠ ⟨0, by decide⟩ := by
        intro h0
        apply huv
        apply p.injective
        rw [hp_u, h0]
      have hrep_rel : related ⟨0, by decide⟩ (stabRep2958 (p v)) := by
        have hfix := stabWord_fixes0 (p v)
        have hmap := stabWord_maps (p v) hpv_ne
        have h1 := (hinv (evalWord2958 (stabWord2958 (p v)))
          (evalWord2958_pres _) ⟨0, by decide⟩ (stabRep2958 (p v))).mp
        rw [hfix, hmap] at h1
        exact h1 hrel0
      have hbase : related ⟨0, by decide⟩ ⟨1, by decide⟩ := by
        have hmem := stabRep_mem (p v) hpv_ne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h
        · rw [h] at hrep_rel; exact hrep_rel
        · rw [h] at hrep_rel; exact bridge2958_2 related heq hinv hrep_rel
        · rw [h] at hrep_rel; exact bridge2958_17 related heq hinv hrep_rel
        · rw [h] at hrep_rel; exact bridge2958_18 related heq hinv hrep_rel
        · rw [h] at hrep_rel; exact bridge2958_19 related heq hinv hrep_rel
        · rw [h] at hrep_rel; exact bridge2958_20 related heq hinv hrep_rel
        · rw [h] at hrep_rel; exact bridge2958_23 related heq hinv hrep_rel
        · rw [h] at hrep_rel; exact bridge2958_25 related heq hinv hrep_rel
        · rw [h] at hrep_rel; exact bridge2958_26 related heq hinv hrep_rel
        · rw [h] at hrep_rel; exact bridge2958_31 related heq hinv hrep_rel
        · rw [h] at hrep_rel; exact bridge2958_49 related heq hinv hrep_rel
        · rw [h] at hrep_rel; exact bridge2958_50 related heq hinv hrep_rel
        · rw [h] at hrep_rel; exact bridge2958_51 related heq hinv hrep_rel
        · rw [h] at hrep_rel; exact bridge2958_58 related heq hinv hrep_rel
      have hall := base_implies_all related heq hinv hbase
      intro a b
      exact heq.trans (heq.symm (hall a)) (hall b)
  · rintro ⟨P, diag, hPunit, hAP⟩
    let A : Matrix (Fin 153) (Fin 153) ℂ :=
      open Classical in fun u v => if arc2958 u v then 1 else 0
    let vC : Fin 153 → ℂ := fun u => (jVec2958 u : ℂ)
    have hAv_eq : ∀ u : Fin 153, Matrix.mulVec A vC u = (avVec2958 u : ℂ) := by
      intro u
      rw [← avVec_eq u, ← mulA2958_eq_fast]
      simp only [Matrix.mulVec, dotProduct, A, vC]
      push_cast
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> simp
    have hA2v_eq : ∀ u : Fin 153, Matrix.mulVec A (Matrix.mulVec A vC) u = (mulA2958Fast avVec2958 u : ℂ) := by
      intro u
      rw [← mulA2958_eq_fast]
      have hsum : Matrix.mulVec A (Matrix.mulVec A vC) u =
          Finset.univ.sum fun w : Fin 153 => A u w * Matrix.mulVec A vC w := rfl
      rw [hsum]
      push_cast
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hAv_eq w]
      dsimp only [A]
      split_ifs <;> simp
    have hA2v_zero : Matrix.mulVec A (Matrix.mulVec A vC) = 0 := by
      ext u
      rw [hA2v_eq u, a2Vec_zero u]
      simp
    have hAv_ne : Matrix.mulVec A vC ≠ 0 := by
      intro h0
      have h1 : Matrix.mulVec A vC ⟨0, by decide⟩ = 0 := congrFun h0 _
      rw [hAv_eq] at h1
      have h2 : avVec2958 ⟨0, by decide⟩ = 0 := by exact_mod_cast h1
      exact avVec_ne h2
    rcases hPunit with ⟨Punit, rfl⟩
    let Pm : Matrix (Fin 153) (Fin 153) ℂ := Punit
    let Q : Matrix (Fin 153) (Fin 153) ℂ := (Punit⁻¹ : (Matrix (Fin 153) (Fin 153) ℂ)ˣ)
    have hPQ : Pm * Q = 1 := Punit.mul_inv
    have hQP : Q * Pm = 1 := Punit.inv_mul
    let wC : Fin 153 → ℂ := Matrix.mulVec Q vC
    have hPw : Matrix.mulVec Pm wC = vC := by
      simp [wC, Matrix.mulVec_mulVec, hPQ]
    have hAeq : A = (fun u v => @ite ℂ (arc2958 u v) (Classical.propDecidable (arc2958 u v)) 1 0) := by
      ext u v
      by_cases h : arc2958 u v <;> simp [A, h]
    have hAP' : A * Pm = Pm * Matrix.diagonal diag := by
      rw [hAeq]
      exact hAP
    have hAP_mul : Matrix.mulVec A vC = Matrix.mulVec Pm (Matrix.mulVec (Matrix.diagonal diag) wC) := by
      rw [← hPw, Matrix.mulVec_mulVec, hAP', ← Matrix.mulVec_mulVec]
    have hA2P_mul : Matrix.mulVec A (Matrix.mulVec A vC) =
        Matrix.mulVec Pm (Matrix.mulVec (Matrix.diagonal diag) (Matrix.mulVec (Matrix.diagonal diag) wC)) := by
      rw [hAP_mul, Matrix.mulVec_mulVec, hAP', ← Matrix.mulVec_mulVec]
    have hD2w : Matrix.mulVec (Matrix.diagonal diag) (Matrix.mulVec (Matrix.diagonal diag) wC) = 0 := by
      have h1 : Matrix.mulVec Q (Matrix.mulVec A (Matrix.mulVec A vC)) = 0 := by
        rw [hA2v_zero, Matrix.mulVec_zero]
      rw [hA2P_mul, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec] at h1
      exact h1
    have hDw : Matrix.mulVec (Matrix.diagonal diag) wC = 0 := by
      ext i
      have hi : Matrix.mulVec (Matrix.diagonal diag) (Matrix.mulVec (Matrix.diagonal diag) wC) i = 0 :=
        congrFun hD2w i
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hi ⊢
      rcases mul_eq_zero.mp hi with hd | hdw
      · rw [hd, zero_mul]
      · exact hdw
    apply hAv_ne
    rw [hAP_mul, hDw, Matrix.mulVec_zero]
