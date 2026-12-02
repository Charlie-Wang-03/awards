import JSP000404Research.FifteenPhaseData

namespace JSP000404Research.FifteenPhase

def occupied (r : Fin 15 → Option Bool) : Finset (Fin 15) :=
  Finset.univ.filter fun c ↦ (r c).isSome

theorem extends_self (r : Fin 15 → Option Bool) : Extends r r := by
  intro c b h
  exact h

theorem extends_update {r s : Fin 15 → Option Bool} (h : Extends r s)
    {c : Fin 15} (hc : s c = none) (b : Bool) :
    Extends r (Function.update s c (some b)) := by
  intro d bit hd
  by_cases hdc : d = c
  · subst d
    have he := h c bit hd
    simp [hc] at he
  · simpa [Function.update, hdc] using h d bit hd

theorem occupied_update {s : Fin 15 → Option Bool} {c : Fin 15}
    (hc : s c = none) (b : Bool) :
    (occupied (Function.update s c (some b))).card = (occupied s).card + 1 := by
  have hset : occupied (Function.update s c (some b)) = insert c (occupied s) := by
    ext d
    by_cases hdc : d = c
    · subst d
      simp [occupied]
    · simp [occupied, Function.update, hdc]
  have hnot : c ∉ occupied s := by simp [occupied, hc]
  rw [hset, Finset.card_insert_of_notMem hnot]

theorem exists_locally_maximal_extension (r : Fin 15 → Option Bool) (hr : LocalValid r) :
    ∃ s : Fin 15 → Option Bool, LocalValid s ∧ Extends r s ∧
      ∀ c, s c = none → ∀ b, ¬LocalValid (Function.update s c (some b)) := by
  classical
  let candidates : Finset (Fin 15 → Option Bool) :=
    Finset.univ.filter fun s ↦ LocalValid s ∧ Extends r s
  have hnonempty : candidates.Nonempty := ⟨r, by simp [candidates, hr, extends_self]⟩
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image candidates (fun s ↦ (occupied s).card) hnonempty
  obtain ⟨hsvalid, hsextends⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨s, hsvalid, hsextends, ?_⟩
  intro c hc b hb
  have hu : Function.update s c (some b) ∈ candidates := by
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hb, extends_update hsextends hc b⟩
  have hm := hmax _ hu
  rw [occupied_update hc b] at hm
  omega

private def prev (c : Fin 15) : Fin 15 := ⟨(c.val + 14) % 15, by omega⟩

private theorem next_eq_iff : ∀ c d : Fin 15, next d = c ↔ d = prev c := by
  decide +kernel

private theorem update_valid_if_neighbours {r : Fin 15 → Option Bool} (hr : LocalValid r)
    (c : Fin 15) (b : Bool) (hout : r (next c) ≠ some b)
    (hin : ∀ d, next d = c → r d ≠ some b) :
    LocalValid (Function.update r c (some b)) := by
  have hnext : ∀ e : Fin 15, next e ≠ e := by decide +kernel
  intro d a hd hdn
  by_cases hdc : d = c
  · subst d
    have hba : b = a := by simpa using hd
    subst a
    have he : r (next c) = some b := by
      simpa only [Function.update_of_ne (hnext c)] using hdn
    exact hout he
  · have hd' : r d = some a := by simpa only [Function.update_of_ne hdc] using hd
    by_cases hnc : next d = c
    · have hba : b = a := by
        simpa only [hnc, Function.update_self, Option.some.injEq] using hdn
      subst a
      exact hin d hnc hd'
    · have hn' : r (next d) = some a := by
        simpa only [Function.update_of_ne hnc] using hdn
      exact hr d a hd' hn'

private def TripleValid (a b c : Option Bool) : Prop :=
  (∀ bit, b = some bit → a ≠ some bit ∧ c ≠ some bit) ∧
  (b = none → (a = some false ∧ c = some true) ∨ (a = some true ∧ c = some false))

private instance (a b c : Option Bool) : Decidable (TripleValid a b c) :=
  inferInstanceAs (Decidable
    ((∀ bit, b = some bit → a ≠ some bit ∧ c ≠ some bit) ∧
      (b = none → (a = some false ∧ c = some true) ∨ (a = some true ∧ c = some false))))

private theorem triple_valid_of_maximal (r : Fin 15 → Option Bool) (hr : LocalValid r)
    (hm : ∀ c, r c = none → ∀ b, ¬LocalValid (Function.update r c (some b)))
    (c : Fin 15) : TripleValid (r (prev c)) (r c) (r (next c)) := by
  have hp : next (prev c) = c := (next_eq_iff c (prev c)).mpr rfl
  constructor
  · intro b hb
    refine ⟨?_, hr c b hb⟩
    intro hprev
    exact hr (prev c) b hprev (by simpa only [hp] using hb)
  · intro hc
    have needed (b : Bool) : r (prev c) = some b ∨ r (next c) = some b := by
      by_contra hn
      have hn' : r (prev c) ≠ some b ∧ r (next c) ≠ some b := not_or.mp hn
      apply hm c hc b
      apply update_valid_if_neighbours hr c b hn'.2
      intro d hd
      simpa only [(next_eq_iff c d).mp hd] using hn'.1
    rcases needed false with hf | hf <;> rcases needed true with ht | ht
    · simp [hf] at ht
    · exact Or.inl ⟨hf, ht⟩
    · exact Or.inr ⟨ht, hf⟩
    · simp [hf] at ht

-- The lookup is only a proposed witness; catalog_pruned checks it in the kernel.
private def digit : Option Bool → ℕ
  | none => 0
  | some true => 1
  | some false => 2

private def rowCode (r : Fin 15 → Option Bool) : ℕ :=
  1 * digit (r 0) + 3 * digit (r 1) + 9 * digit (r 2) +
  27 * digit (r 3) + 81 * digit (r 4) + 243 * digit (r 5) +
  729 * digit (r 6) + 2187 * digit (r 7) + 6561 * digit (r 8) +
  19683 * digit (r 9) + 59049 * digit (r 10) + 177147 * digit (r 11) +
  531441 * digit (r 12) + 1594323 * digit (r 13) + 4782969 * digit (r 14)

private def lookup (code : ℕ) : Fin 1366 :=
  if code < 8303765 then
    if code < 4149259 then
      if code < 2977862 then
        if code < 2733323 then
          if code < 2024849 then
            if code < 1985207 then
              if code < 1982324 then
                if code < 1973615 then
                  if code < 1973090 then
                    if code < 1972982 then
                      1365
                    else
                      1363
                  else
                    if code < 1973129 then
                      1361
                    else
                      if code < 1973576 then
                        1359
                      else
                        1357
                else
                  if code < 1973993 then
                    if code < 1973939 then
                      1355
                    else
                      1353
                  else
                    if code < 1974029 then
                      1351
                    else
                      if code < 1974035 then
                        1349
                      else
                        1347
              else
                if code < 1982783 then
                  if code < 1982687 then
                    if code < 1982363 then
                      1345
                    else
                      1343
                  else
                    if code < 1982741 then
                      1341
                    else
                      if code < 1982777 then
                        1339
                      else
                        1337
                else
                  if code < 1984235 then
                    if code < 1984145 then
                      1335
                    else
                      if code < 1984199 then
                        1333
                      else
                        1331
                  else
                    if code < 1984241 then
                      1329
                    else
                      if code < 1985171 then
                        1327
                      else
                        1325
            else
              if code < 2022143 then
                if code < 1985522 then
                  if code < 1985369 then
                    if code < 1985213 then
                      1323
                    else
                      1321
                  else
                    if code < 1985375 then
                      1319
                    else
                      if code < 1985483 then
                        1317
                      else
                        1315
                else
                  if code < 2021729 then
                    if code < 2021690 then
                      1313
                    else
                      1311
                  else
                    if code < 2022053 then
                      1309
                    else
                      if code < 2022107 then
                        1307
                      else
                        1305
              else
                if code < 2023607 then
                  if code < 2023511 then
                    if code < 2022149 then
                      1303
                    else
                      1301
                  else
                    if code < 2023565 then
                      1299
                    else
                      if code < 2023601 then
                        1297
                      else
                        1295
                else
                  if code < 2024579 then
                    if code < 2024537 then
                      1293
                    else
                      if code < 2024573 then
                        1291
                      else
                        1289
                  else
                    if code < 2024735 then
                      1287
                    else
                      if code < 2024741 then
                        1285
                      else
                        1283
          else
            if code < 2058275 then
              if code < 2050985 then
                if code < 2049851 then
                  if code < 2049755 then
                    if code < 2024888 then
                      1281
                    else
                      1279
                  else
                    if code < 2049809 then
                      1277
                    else
                      if code < 2049845 then
                        1275
                      else
                        1273
                else
                  if code < 2050817 then
                    if code < 2050781 then
                      1271
                    else
                      1269
                  else
                    if code < 2050823 then
                      1267
                    else
                      if code < 2050979 then
                        1265
                      else
                        1263
              else
                if code < 2055197 then
                  if code < 2051132 then
                    if code < 2051093 then
                      1261
                    else
                      1259
                  else
                    if code < 2055155 then
                      1257
                    else
                      if code < 2055191 then
                        1255
                      else
                        1253
                else
                  if code < 2055467 then
                    if code < 2055353 then
                      1251
                    else
                      if code < 2055359 then
                        1249
                      else
                        1247
                  else
                    if code < 2055506 then
                      1245
                    else
                      if code < 2058269 then
                        1243
                      else
                        1241
            else
              if code < 2730641 then
                if code < 2059232 then
                  if code < 2058422 then
                    if code < 2058383 then
                      1239
                    else
                      1237
                  else
                    if code < 2058869 then
                      1235
                    else
                      if code < 2058908 then
                        1233
                      else
                        1231
                else
                  if code < 2059328 then
                    if code < 2059286 then
                      1229
                    else
                      if code < 2059322 then
                        1227
                      else
                        1225
                  else
                    if code < 2730278 then
                      1223
                    else
                      if code < 2730317 then
                        1221
                      else
                        1219
              else
                if code < 2732153 then
                  if code < 2730731 then
                    if code < 2730695 then
                      1217
                    else
                      1215
                  else
                    if code < 2730737 then
                      1213
                    else
                      if code < 2732099 then
                        1211
                      else
                        1209
                else
                  if code < 2733125 then
                    if code < 2732189 then
                      1207
                    else
                      if code < 2732195 then
                        1205
                      else
                        1203
                  else
                    if code < 2733161 then
                      1201
                    else
                      if code < 2733167 then
                        1199
                      else
                        1197
        else
          if code < 2877818 then
            if code < 2764094 then
              if code < 2759411 then
                if code < 2758397 then
                  if code < 2733437 then
                    if code < 2733329 then
                      1195
                    else
                      1193
                  else
                    if code < 2733476 then
                      1191
                    else
                      if code < 2758343 then
                        1189
                      else
                        1187
                else
                  if code < 2758439 then
                    if code < 2758433 then
                      1185
                    else
                      1183
                  else
                    if code < 2759369 then
                      1181
                    else
                      if code < 2759405 then
                        1179
                      else
                        1177
              else
                if code < 2763743 then
                  if code < 2759573 then
                    if code < 2759567 then
                      1175
                    else
                      1173
                  else
                    if code < 2759681 then
                      1171
                    else
                      if code < 2759720 then
                        1169
                      else
                        1167
                else
                  if code < 2763941 then
                    if code < 2763779 then
                      1165
                    else
                      if code < 2763785 then
                        1163
                      else
                        1161
                  else
                    if code < 2763947 then
                      1159
                    else
                      if code < 2764055 then
                        1157
                      else
                        1155
            else
              if code < 2767916 then
                if code < 2767457 then
                  if code < 2766863 then
                    if code < 2766857 then
                      1153
                    else
                      1151
                  else
                    if code < 2766971 then
                      1149
                    else
                      if code < 2767010 then
                        1147
                      else
                        1145
                else
                  if code < 2767820 then
                    if code < 2767496 then
                      1143
                    else
                      1141
                  else
                    if code < 2767874 then
                      1139
                    else
                      if code < 2767910 then
                        1137
                      else
                        1135
              else
                if code < 2877467 then
                  if code < 2876495 then
                    if code < 2876441 then
                      1133
                    else
                      1131
                  else
                    if code < 2876531 then
                      1129
                    else
                      if code < 2876537 then
                        1127
                      else
                        1125
                else
                  if code < 2877665 then
                    if code < 2877503 then
                      1123
                    else
                      if code < 2877509 then
                        1121
                      else
                        1119
                  else
                    if code < 2877671 then
                      1117
                    else
                      if code < 2877779 then
                        1115
                      else
                        1113
          else
            if code < 2960771 then
              if code < 2885069 then
                if code < 2882045 then
                  if code < 2881877 then
                    if code < 2881841 then
                      1111
                    else
                      1109
                  else
                    if code < 2881883 then
                      1107
                    else
                      if code < 2882039 then
                        1105
                      else
                        1103
                else
                  if code < 2882192 then
                    if code < 2882153 then
                      1101
                    else
                      1099
                  else
                    if code < 2884955 then
                      1097
                    else
                      if code < 2884961 then
                        1095
                      else
                        1093
              else
                if code < 2885972 then
                  if code < 2885555 then
                    if code < 2885108 then
                      1091
                    else
                      1089
                  else
                    if code < 2885594 then
                      1087
                    else
                      if code < 2885918 then
                        1085
                      else
                        1083
                else
                  if code < 2960573 then
                    if code < 2886008 then
                      1081
                    else
                      if code < 2886014 then
                        1079
                      else
                        1077
                  else
                    if code < 2960609 then
                      1075
                    else
                      if code < 2960615 then
                        1073
                      else
                        1071
            else
              if code < 2964704 then
                if code < 2963693 then
                  if code < 2960885 then
                    if code < 2960777 then
                      1069
                    else
                      1067
                  else
                    if code < 2960924 then
                      1065
                    else
                      if code < 2963687 then
                        1063
                      else
                        1061
                else
                  if code < 2964287 then
                    if code < 2963801 then
                      1059
                    else
                      if code < 2963840 then
                        1057
                      else
                        1055
                  else
                    if code < 2964326 then
                      1053
                    else
                      if code < 2964650 then
                        1051
                      else
                        1049
              else
                if code < 2976923 then
                  if code < 2964746 then
                    if code < 2964740 then
                      1047
                    else
                      1045
                  else
                    if code < 2976809 then
                      1043
                    else
                      if code < 2976815 then
                        1041
                      else
                        1039
                else
                  if code < 2977448 then
                    if code < 2976962 then
                      1037
                    else
                      if code < 2977409 then
                        1035
                      else
                        1033
                  else
                    if code < 2977772 then
                      1031
                    else
                      if code < 2977826 then
                        1029
                      else
                        1027
      else
        if code < 3520441 then
          if code < 3417343 then
            if code < 3407932 then
              if code < 2988068 then
                if code < 2986574 then
                  if code < 2986157 then
                    if code < 2977868 then
                      1025
                    else
                      1023
                  else
                    if code < 2986196 then
                      1021
                    else
                      if code < 2986520 then
                        1019
                      else
                        1017
                else
                  if code < 2986616 then
                    if code < 2986610 then
                      1015
                    else
                      1013
                  else
                    if code < 2987978 then
                      1011
                    else
                      if code < 2988032 then
                        1009
                      else
                        1007
              else
                if code < 2989202 then
                  if code < 2989004 then
                    if code < 2988074 then
                      1005
                    else
                      1003
                  else
                    if code < 2989040 then
                      1001
                    else
                      if code < 2989046 then
                        999
                      else
                        997
                else
                  if code < 2989355 then
                    if code < 2989208 then
                      995
                    else
                      if code < 2989316 then
                        993
                      else
                        991
                  else
                    if code < 3407866 then
                      989
                    else
                      if code < 3407878 then
                        1364
                      else
                        1362
            else
              if code < 3413491 then
                if code < 3409225 then
                  if code < 3408904 then
                    if code < 3407983 then
                      1360
                    else
                      1358
                  else
                    if code < 3408955 then
                      1356
                    else
                      if code < 3409117 then
                        1354
                      else
                        1352
                else
                  if code < 3409255 then
                    if code < 3409243 then
                      1350
                    else
                      1348
                  else
                    if code < 3413278 then
                      1346
                    else
                      if code < 3413329 then
                        1344
                      else
                        1342
              else
                if code < 3416515 then
                  if code < 3413617 then
                    if code < 3413599 then
                      1340
                    else
                      1338
                  else
                    if code < 3413629 then
                      1336
                    else
                      if code < 3416407 then
                        1334
                      else
                        1332
                else
                  if code < 3417001 then
                    if code < 3416533 then
                      1330
                    else
                      if code < 3416545 then
                        1328
                      else
                        1326
                  else
                    if code < 3417019 then
                      1324
                    else
                      if code < 3417031 then
                        1322
                      else
                        1320
          else
            if code < 3508261 then
              if code < 3495139 then
                if code < 3492061 then
                  if code < 3417409 then
                    if code < 3417355 then
                      1318
                    else
                      1316
                  else
                    if code < 3417460 then
                      1314
                    else
                      if code < 3492010 then
                        1312
                      else
                        1310
                else
                  if code < 3492331 then
                    if code < 3492223 then
                      1308
                    else
                      1306
                  else
                    if code < 3492349 then
                      1304
                    else
                      if code < 3492361 then
                        1302
                      else
                        1300
              else
                if code < 3495751 then
                  if code < 3495265 then
                    if code < 3495247 then
                      1298
                    else
                      1296
                  else
                    if code < 3495277 then
                      1294
                    else
                      if code < 3495733 then
                        1292
                      else
                        1290
                else
                  if code < 3496087 then
                    if code < 3495763 then
                      1288
                    else
                      if code < 3496075 then
                        1286
                      else
                        1284
                  else
                    if code < 3496141 then
                      1282
                    else
                      if code < 3496192 then
                        1280
                      else
                        1278
            else
              if code < 3517603 then
                if code < 3508873 then
                  if code < 3508387 then
                    if code < 3508369 then
                      1276
                    else
                      1274
                  else
                    if code < 3508399 then
                      1272
                    else
                      if code < 3508855 then
                        1270
                      else
                        1268
                else
                  if code < 3509209 then
                    if code < 3508885 then
                      1266
                    else
                      if code < 3509197 then
                        1264
                      else
                        1262
                  else
                    if code < 3509263 then
                      1260
                    else
                      if code < 3509314 then
                        1258
                      else
                        1256
              else
                if code < 3518011 then
                  if code < 3517633 then
                    if code < 3517621 then
                      1254
                    else
                      1252
                  else
                    if code < 3517945 then
                      1250
                    else
                      if code < 3517957 then
                        1248
                      else
                        1246
                else
                  if code < 3519415 then
                    if code < 3518062 then
                      1244
                    else
                      if code < 3519403 then
                        1242
                      else
                        1240
                  else
                    if code < 3519469 then
                      1238
                    else
                      if code < 3519520 then
                        1236
                      else
                        1234
        else
          if code < 3873763 then
            if code < 3850435 then
              if code < 3846643 then
                if code < 3520792 then
                  if code < 3520654 then
                    if code < 3520492 then
                      1232
                    else
                      1230
                  else
                    if code < 3520762 then
                      1228
                    else
                      if code < 3520780 then
                        1226
                      else
                        1224
                else
                  if code < 3846355 then
                    if code < 3846304 then
                      1222
                    else
                      1220
                  else
                    if code < 3846517 then
                      1218
                    else
                      if code < 3846625 then
                        1216
                      else
                        1214
              else
                if code < 3849571 then
                  if code < 3849433 then
                    if code < 3846655 then
                      1212
                    else
                      1210
                  else
                    if code < 3849541 then
                      1208
                    else
                      if code < 3849559 then
                        1206
                      else
                        1204
                else
                  if code < 3850057 then
                    if code < 3850027 then
                      1202
                    else
                      if code < 3850045 then
                        1200
                      else
                        1198
                  else
                    if code < 3850369 then
                      1196
                    else
                      if code < 3850381 then
                        1194
                      else
                        1192
            else
              if code < 3863557 then
                if code < 3862693 then
                  if code < 3862555 then
                    if code < 3850486 then
                      1190
                    else
                      1188
                  else
                    if code < 3862663 then
                      1186
                    else
                      if code < 3862681 then
                        1184
                      else
                        1182
                else
                  if code < 3863179 then
                    if code < 3863149 then
                      1180
                    else
                      if code < 3863167 then
                        1178
                      else
                        1176
                  else
                    if code < 3863491 then
                      1174
                    else
                      if code < 3863503 then
                        1172
                      else
                        1170
              else
                if code < 3872239 then
                  if code < 3871897 then
                    if code < 3863608 then
                      1168
                    else
                      1166
                  else
                    if code < 3871915 then
                      1164
                    else
                      if code < 3871927 then
                        1162
                      else
                        1160
                else
                  if code < 3872356 then
                    if code < 3872251 then
                      1158
                    else
                      if code < 3872305 then
                        1156
                      else
                        1154
                  else
                    if code < 3873697 then
                      1152
                    else
                      if code < 3873709 then
                        1150
                      else
                        1148
          else
            if code < 4108123 then
              if code < 4098877 then
                if code < 3875056 then
                  if code < 3874735 then
                    if code < 3873814 then
                      1146
                    else
                      1144
                  else
                    if code < 3874786 then
                      1142
                    else
                      if code < 3874948 then
                        1140
                      else
                        1138
                else
                  if code < 3875086 then
                    if code < 3875074 then
                      1136
                    else
                      1134
                  else
                    if code < 4098751 then
                      1132
                    else
                      if code < 4098859 then
                        1130
                      else
                        1128
              else
                if code < 4099687 then
                  if code < 4099345 then
                    if code < 4098889 then
                      1126
                    else
                      1124
                  else
                    if code < 4099363 then
                      1122
                    else
                      if code < 4099375 then
                        1120
                      else
                        1118
                else
                  if code < 4099804 then
                    if code < 4099699 then
                      1116
                    else
                      if code < 4099753 then
                        1114
                      else
                        1112
                  else
                    if code < 4108093 then
                      1110
                    else
                      if code < 4108111 then
                        1108
                      else
                        1106
            else
              if code < 4111144 then
                if code < 4109893 then
                  if code < 4108447 then
                    if code < 4108435 then
                      1104
                    else
                      1102
                  else
                    if code < 4108501 then
                      1100
                    else
                      if code < 4108552 then
                        1098
                      else
                        1096
                else
                  if code < 4110010 then
                    if code < 4109905 then
                      1094
                    else
                      if code < 4109959 then
                        1092
                      else
                        1090
                  else
                    if code < 4110931 then
                      1088
                    else
                      if code < 4110982 then
                        1086
                      else
                        1084
              else
                if code < 4147477 then
                  if code < 4111270 then
                    if code < 4111252 then
                      1082
                    else
                      1080
                  else
                    if code < 4111282 then
                      1078
                    else
                      if code < 4147459 then
                        1076
                      else
                        1074
                else
                  if code < 4147813 then
                    if code < 4147489 then
                      1072
                    else
                      if code < 4147801 then
                        1070
                      else
                        1068
                  else
                    if code < 4147867 then
                      1066
                    else
                      if code < 4147918 then
                        1064
                      else
                        1062
    else
      if code < 6152486 then
        if code < 5952587 then
          if code < 5919287 then
            if code < 4180966 then
              if code < 4175503 then
                if code < 4150348 then
                  if code < 4149325 then
                    if code < 4149271 then
                      1060
                    else
                      1058
                  else
                    if code < 4149376 then
                      1056
                    else
                      if code < 4150297 then
                        1054
                      else
                        1052
                else
                  if code < 4150618 then
                    if code < 4150510 then
                      1050
                    else
                      1048
                  else
                    if code < 4150636 then
                      1046
                    else
                      if code < 4150648 then
                        1044
                      else
                        1042
              else
                if code < 4176592 then
                  if code < 4175569 then
                    if code < 4175515 then
                      1040
                    else
                      1038
                  else
                    if code < 4175620 then
                      1036
                    else
                      if code < 4176541 then
                        1034
                      else
                        1032
                else
                  if code < 4176880 then
                    if code < 4176754 then
                      1030
                    else
                      if code < 4176862 then
                        1028
                      else
                        1026
                  else
                    if code < 4176892 then
                      1024
                    else
                      if code < 4180915 then
                        1022
                      else
                        1020
            else
              if code < 4184656 then
                if code < 4184044 then
                  if code < 4181236 then
                    if code < 4181128 then
                      1018
                    else
                      1016
                  else
                    if code < 4181254 then
                      1014
                    else
                      if code < 4181266 then
                        1012
                      else
                        1010
                else
                  if code < 4184170 then
                    if code < 4184152 then
                      1008
                    else
                      1006
                  else
                    if code < 4184182 then
                      1004
                    else
                      if code < 4184638 then
                        1002
                      else
                        1000
              else
                if code < 4185097 then
                  if code < 4184980 then
                    if code < 4184668 then
                      998
                    else
                      996
                  else
                    if code < 4184992 then
                      994
                    else
                      if code < 4185046 then
                        992
                      else
                        990
                else
                  if code < 5918946 then
                    if code < 5918924 then
                      988
                    else
                      if code < 5918928 then
                        987
                      else
                        985
                  else
                    if code < 5918963 then
                      983
                    else
                      if code < 5919270 then
                        981
                      else
                        979
          else
            if code < 5922122 then
              if code < 5920845 then
                if code < 5920728 then
                  if code < 5919377 then
                    if code < 5919341 then
                      977
                    else
                      975
                  else
                    if code < 5919383 then
                      973
                    else
                      if code < 5919387 then
                        971
                      else
                        969
                else
                  if code < 5920799 then
                    if code < 5920745 then
                      967
                    else
                      965
                  else
                    if code < 5920835 then
                      963
                    else
                      if code < 5920841 then
                        961
                      else
                        959
              else
                if code < 5921969 then
                  if code < 5921807 then
                    if code < 5921771 then
                      957
                    else
                      955
                  else
                    if code < 5921813 then
                      953
                    else
                      if code < 5921817 then
                        951
                      else
                        949
                else
                  if code < 5922083 then
                    if code < 5921975 then
                      947
                    else
                      if code < 5921979 then
                        945
                      else
                        943
                  else
                    if code < 5922087 then
                      941
                    else
                      if code < 5922105 then
                        939
                      else
                        937
            else
              if code < 5948213 then
                if code < 5947085 then
                  if code < 5946989 then
                    if code < 5946972 then
                      935
                    else
                      933
                  else
                    if code < 5947043 then
                      931
                    else
                      if code < 5947079 then
                        929
                      else
                        927
                else
                  if code < 5948051 then
                    if code < 5947089 then
                      925
                    else
                      if code < 5948015 then
                        923
                      else
                        921
                  else
                    if code < 5948057 then
                      919
                    else
                      if code < 5948061 then
                        917
                      else
                        915
              else
                if code < 5948349 then
                  if code < 5948223 then
                    if code < 5948219 then
                      913
                    else
                      911
                  else
                    if code < 5948327 then
                      909
                    else
                      if code < 5948331 then
                        907
                      else
                        905
                else
                  if code < 5952425 then
                    if code < 5948366 then
                      903
                    else
                      if code < 5952389 then
                        901
                      else
                        899
                  else
                    if code < 5952431 then
                      897
                    else
                      if code < 5952435 then
                        895
                      else
                        893
        else
          if code < 6070529 then
            if code < 5956556 then
              if code < 5955617 then
                if code < 5952723 then
                  if code < 5952597 then
                    if code < 5952593 then
                      891
                    else
                      889
                  else
                    if code < 5952701 then
                      887
                    else
                      if code < 5952705 then
                        885
                      else
                        883
                else
                  if code < 5955503 then
                    if code < 5952740 then
                      881
                    else
                      879
                  else
                    if code < 5955509 then
                      877
                    else
                      if code < 5955513 then
                        875
                      else
                        873
              else
                if code < 5956107 then
                  if code < 5955639 then
                    if code < 5955621 then
                      871
                    else
                      869
                  else
                    if code < 5955656 then
                      867
                    else
                      if code < 5956103 then
                        865
                      else
                        863
                else
                  if code < 5956449 then
                    if code < 5956125 then
                      861
                    else
                      if code < 5956142 then
                        859
                      else
                        857
                  else
                    if code < 5956466 then
                      855
                    else
                      if code < 5956520 then
                        853
                      else
                        851
            else
              if code < 6066155 then
                if code < 6065141 then
                  if code < 5956566 then
                    if code < 5956562 then
                      849
                    else
                      847
                  else
                    if code < 6065070 then
                      845
                    else
                      if code < 6065087 then
                        843
                      else
                        841
                else
                  if code < 6065187 then
                    if code < 6065177 then
                      839
                    else
                      if code < 6065183 then
                        837
                      else
                        835
                  else
                    if code < 6066113 then
                      833
                    else
                      if code < 6066149 then
                        831
                      else
                        829
              else
                if code < 6066425 then
                  if code < 6066311 then
                    if code < 6066159 then
                      827
                    else
                      825
                  else
                    if code < 6066317 then
                      823
                    else
                      if code < 6066321 then
                        821
                      else
                        819
                else
                  if code < 6066464 then
                    if code < 6066429 then
                      817
                    else
                      if code < 6066447 then
                        815
                      else
                        813
                  else
                    if code < 6070487 then
                      811
                    else
                      if code < 6070523 then
                        809
                      else
                        807
          else
            if code < 6074564 then
              if code < 6073607 then
                if code < 6070799 then
                  if code < 6070685 then
                    if code < 6070533 then
                      805
                    else
                      803
                  else
                    if code < 6070691 then
                      801
                    else
                      if code < 6070695 then
                        799
                      else
                        797
                else
                  if code < 6070821 then
                    if code < 6070803 then
                      795
                    else
                      793
                  else
                    if code < 6070838 then
                      791
                    else
                      if code < 6073601 then
                        789
                      else
                        787
              else
                if code < 6073754 then
                  if code < 6073715 then
                    if code < 6073611 then
                      785
                    else
                      783
                  else
                    if code < 6073719 then
                      781
                    else
                      if code < 6073737 then
                        779
                      else
                        777
                else
                  if code < 6074223 then
                    if code < 6074201 then
                      775
                    else
                      if code < 6074205 then
                        773
                      else
                        771
                  else
                    if code < 6074240 then
                      769
                    else
                      if code < 6074547 then
                        767
                      else
                        765
            else
              if code < 6149427 then
                if code < 6149219 then
                  if code < 6074654 then
                    if code < 6074618 then
                      763
                    else
                      761
                  else
                    if code < 6074660 then
                      759
                    else
                      if code < 6074664 then
                        757
                      else
                        755
                else
                  if code < 6149265 then
                    if code < 6149255 then
                      753
                    else
                      if code < 6149261 then
                        751
                      else
                        749
                  else
                    if code < 6149417 then
                      747
                    else
                      if code < 6149423 then
                        745
                      else
                        743
              else
                if code < 6152333 then
                  if code < 6149535 then
                    if code < 6149531 then
                      741
                    else
                      739
                  else
                    if code < 6149553 then
                      737
                    else
                      if code < 6149570 then
                        735
                      else
                        733
                else
                  if code < 6152447 then
                    if code < 6152339 then
                      731
                    else
                      if code < 6152343 then
                        729
                      else
                        727
                  else
                    if code < 6152451 then
                      725
                    else
                      if code < 6152469 then
                        723
                      else
                        721
      else
        if code < 8199375 then
          if code < 6176720 then
            if code < 6166094 then
              if code < 6153396 then
                if code < 6153279 then
                  if code < 6152937 then
                    if code < 6152933 then
                      719
                    else
                      717
                  else
                    if code < 6152955 then
                      715
                    else
                      if code < 6152972 then
                        713
                      else
                        711
                else
                  if code < 6153350 then
                    if code < 6153296 then
                      709
                    else
                      707
                  else
                    if code < 6153386 then
                      705
                    else
                      if code < 6153392 then
                        703
                      else
                        701
              else
                if code < 6165573 then
                  if code < 6165461 then
                    if code < 6165455 then
                      699
                    else
                      697
                  else
                    if code < 6165465 then
                      695
                    else
                      if code < 6165569 then
                        693
                      else
                        691
                else
                  if code < 6166055 then
                    if code < 6165591 then
                      689
                    else
                      if code < 6165608 then
                        687
                      else
                        685
                  else
                    if code < 6166059 then
                      683
                    else
                      if code < 6166077 then
                        681
                      else
                        679
            else
              if code < 6174842 then
                if code < 6166514 then
                  if code < 6166418 then
                    if code < 6166401 then
                      677
                    else
                      675
                  else
                    if code < 6166472 then
                      673
                    else
                      if code < 6166508 then
                        671
                      else
                        669
                else
                  if code < 6174803 then
                    if code < 6166518 then
                      667
                    else
                      665
                  else
                    if code < 6174807 then
                      663
                    else
                      if code < 6174825 then
                        661
                      else
                        659
              else
                if code < 6175262 then
                  if code < 6175166 then
                    if code < 6175149 then
                      657
                    else
                      655
                  else
                    if code < 6175220 then
                      653
                    else
                      if code < 6175256 then
                        651
                      else
                        649
                else
                  if code < 6176624 then
                    if code < 6175266 then
                      647
                    else
                      if code < 6176607 then
                        645
                      else
                        643
                  else
                    if code < 6176678 then
                      641
                    else
                      if code < 6176714 then
                        639
                      else
                        637
          else
            if code < 8191919 then
              if code < 6177966 then
                if code < 6177696 then
                  if code < 6177650 then
                    if code < 6176724 then
                      635
                    else
                      633
                  else
                    if code < 6177686 then
                      631
                    else
                      if code < 6177692 then
                        629
                      else
                        627
                else
                  if code < 6177854 then
                    if code < 6177848 then
                      625
                    else
                      623
                  else
                    if code < 6177858 then
                      621
                    else
                      if code < 6177962 then
                        619
                      else
                        617
              else
                if code < 8190905 then
                  if code < 6178001 then
                    if code < 6177984 then
                      615
                    else
                      613
                  else
                    if code < 8190834 then
                      611
                    else
                      if code < 8190851 then
                        609
                      else
                        607
                else
                  if code < 8190951 then
                    if code < 8190941 then
                      605
                    else
                      if code < 8190947 then
                        603
                      else
                        601
                  else
                    if code < 8191877 then
                      599
                    else
                      if code < 8191913 then
                        597
                      else
                        595
            else
              if code < 8196293 then
                if code < 8192189 then
                  if code < 8192075 then
                    if code < 8191923 then
                      593
                    else
                      591
                  else
                    if code < 8192081 then
                      589
                    else
                      if code < 8192085 then
                        587
                      else
                        585
                else
                  if code < 8192228 then
                    if code < 8192193 then
                      583
                    else
                      if code < 8192211 then
                        581
                      else
                        579
                  else
                    if code < 8196251 then
                      577
                    else
                      if code < 8196287 then
                        575
                      else
                        573
              else
                if code < 8196563 then
                  if code < 8196449 then
                    if code < 8196297 then
                      571
                    else
                      569
                  else
                    if code < 8196455 then
                      567
                    else
                      if code < 8196459 then
                        565
                      else
                        563
                else
                  if code < 8196602 then
                    if code < 8196567 then
                      561
                    else
                      if code < 8196585 then
                        559
                      else
                        557
                  else
                    if code < 8199365 then
                      555
                    else
                      if code < 8199371 then
                        553
                      else
                        551
        else
          if code < 8291219 then
            if code < 8275191 then
              if code < 8200328 then
                if code < 8199965 then
                  if code < 8199483 then
                    if code < 8199479 then
                      549
                    else
                      547
                  else
                    if code < 8199501 then
                      545
                    else
                      if code < 8199518 then
                        543
                      else
                        541
                else
                  if code < 8199987 then
                    if code < 8199969 then
                      539
                    else
                      537
                  else
                    if code < 8200004 then
                      535
                    else
                      if code < 8200311 then
                        533
                      else
                        531
              else
                if code < 8274983 then
                  if code < 8200418 then
                    if code < 8200382 then
                      529
                    else
                      527
                  else
                    if code < 8200424 then
                      525
                    else
                      if code < 8200428 then
                        523
                      else
                        521
                else
                  if code < 8275029 then
                    if code < 8275019 then
                      519
                    else
                      if code < 8275025 then
                        517
                      else
                        515
                  else
                    if code < 8275181 then
                      513
                    else
                      if code < 8275187 then
                        511
                      else
                        509
            else
              if code < 8278250 then
                if code < 8278097 then
                  if code < 8275299 then
                    if code < 8275295 then
                      507
                    else
                      505
                  else
                    if code < 8275317 then
                      503
                    else
                      if code < 8275334 then
                        501
                      else
                        499
                else
                  if code < 8278211 then
                    if code < 8278103 then
                      497
                    else
                      if code < 8278107 then
                        495
                      else
                        493
                  else
                    if code < 8278215 then
                      491
                    else
                      if code < 8278233 then
                        489
                      else
                        487
              else
                if code < 8279043 then
                  if code < 8278701 then
                    if code < 8278697 then
                      485
                    else
                      483
                  else
                    if code < 8278719 then
                      481
                    else
                      if code < 8278736 then
                        479
                      else
                        477
                else
                  if code < 8279150 then
                    if code < 8279060 then
                      475
                    else
                      if code < 8279114 then
                        473
                      else
                        471
                  else
                    if code < 8279156 then
                      469
                    else
                      if code < 8279160 then
                        467
                      else
                        465
          else
            if code < 8300913 then
              if code < 8291858 then
                if code < 8291355 then
                  if code < 8291229 then
                    if code < 8291225 then
                      463
                    else
                      461
                  else
                    if code < 8291333 then
                      459
                    else
                      if code < 8291337 then
                        457
                      else
                        455
                else
                  if code < 8291819 then
                    if code < 8291372 then
                      453
                    else
                      451
                  else
                    if code < 8291823 then
                      449
                    else
                      if code < 8291841 then
                        447
                      else
                        445
              else
                if code < 8292278 then
                  if code < 8292182 then
                    if code < 8292165 then
                      443
                    else
                      441
                  else
                    if code < 8292236 then
                      439
                    else
                      if code < 8292272 then
                        437
                      else
                        435
                else
                  if code < 8300571 then
                    if code < 8292282 then
                      433
                    else
                      if code < 8300567 then
                        431
                      else
                        429
                  else
                    if code < 8300589 then
                      427
                    else
                      if code < 8300606 then
                        425
                      else
                        423
            else
              if code < 8302488 then
                if code < 8301030 then
                  if code < 8300984 then
                    if code < 8300930 then
                      421
                    else
                      419
                  else
                    if code < 8301020 then
                      417
                    else
                      if code < 8301026 then
                        415
                      else
                        413
                else
                  if code < 8302442 then
                    if code < 8302371 then
                      411
                    else
                      if code < 8302388 then
                        409
                      else
                        407
                  else
                    if code < 8302478 then
                      405
                    else
                      if code < 8302484 then
                        403
                      else
                        401
              else
                if code < 8303612 then
                  if code < 8303450 then
                    if code < 8303414 then
                      399
                    else
                      397
                  else
                    if code < 8303456 then
                      395
                    else
                      if code < 8303460 then
                        393
                      else
                        391
                else
                  if code < 8303726 then
                    if code < 8303618 then
                      389
                    else
                      if code < 8303622 then
                        387
                      else
                        385
                  else
                    if code < 8303730 then
                      383
                    else
                      if code < 8303748 then
                        381
                      else
                        379
  else
    if code < 10553833 then
      if code < 8964222 then
        if code < 8882672 then
          if code < 8646530 then
            if code < 8633013 then
              if code < 8629611 then
                if code < 8629475 then
                  if code < 8629313 then
                    if code < 8629277 then
                      377
                    else
                      375
                  else
                    if code < 8629319 then
                      373
                    else
                      if code < 8629323 then
                        371
                      else
                        369
                else
                  if code < 8629485 then
                    if code < 8629481 then
                      367
                    else
                      365
                  else
                    if code < 8629589 then
                      363
                    else
                      if code < 8629593 then
                        361
                      else
                        359
              else
                if code < 8632505 then
                  if code < 8632391 then
                    if code < 8629628 then
                      357
                    else
                      355
                  else
                    if code < 8632397 then
                      353
                    else
                      if code < 8632401 then
                        351
                      else
                        349
                else
                  if code < 8632544 then
                    if code < 8632509 then
                      347
                    else
                      if code < 8632527 then
                        345
                      else
                        343
                  else
                    if code < 8632991 then
                      341
                    else
                      if code < 8632995 then
                        339
                      else
                        337
            else
              if code < 8645523 then
                if code < 8633444 then
                  if code < 8633337 then
                    if code < 8633030 then
                      335
                    else
                      333
                  else
                    if code < 8633354 then
                      331
                    else
                      if code < 8633408 then
                        329
                      else
                        327
                else
                  if code < 8633454 then
                    if code < 8633450 then
                      325
                    else
                      323
                  else
                    if code < 8645513 then
                      321
                    else
                      if code < 8645519 then
                        319
                      else
                        317
              else
                if code < 8646113 then
                  if code < 8645631 then
                    if code < 8645627 then
                      315
                    else
                      313
                  else
                    if code < 8645649 then
                      311
                    else
                      if code < 8645666 then
                        309
                      else
                        307
                else
                  if code < 8646152 then
                    if code < 8646117 then
                      305
                    else
                      if code < 8646135 then
                        303
                      else
                        301
                  else
                    if code < 8646459 then
                      299
                    else
                      if code < 8646476 then
                        297
                      else
                        295
          else
            if code < 8657744 then
              if code < 8655278 then
                if code < 8654865 then
                  if code < 8646572 then
                    if code < 8646566 then
                      293
                    else
                      291
                  else
                    if code < 8646576 then
                      289
                    else
                      if code < 8654861 then
                        287
                      else
                        285
                else
                  if code < 8654900 then
                    if code < 8654883 then
                      283
                    else
                      281
                  else
                    if code < 8655207 then
                      279
                    else
                      if code < 8655224 then
                        277
                      else
                        275
              else
                if code < 8656682 then
                  if code < 8655320 then
                    if code < 8655314 then
                      273
                    else
                      271
                  else
                    if code < 8655324 then
                      269
                    else
                      if code < 8656665 then
                        267
                      else
                        265
                else
                  if code < 8656778 then
                    if code < 8656736 then
                      263
                    else
                      if code < 8656772 then
                        261
                      else
                        259
                  else
                    if code < 8656782 then
                      257
                    else
                      if code < 8657708 then
                        255
                      else
                        253
            else
              if code < 8881715 then
                if code < 8657916 then
                  if code < 8657754 then
                    if code < 8657750 then
                      251
                    else
                      249
                  else
                    if code < 8657906 then
                      247
                    else
                      if code < 8657912 then
                        245
                      else
                        243
                else
                  if code < 8658042 then
                    if code < 8658020 then
                      241
                    else
                      if code < 8658024 then
                        239
                      else
                        237
                  else
                    if code < 8658059 then
                      235
                    else
                      if code < 8881709 then
                        233
                      else
                        231
              else
                if code < 8881862 then
                  if code < 8881823 then
                    if code < 8881719 then
                      229
                    else
                      227
                  else
                    if code < 8881827 then
                      225
                    else
                      if code < 8881845 then
                        223
                      else
                        221
                else
                  if code < 8882331 then
                    if code < 8882309 then
                      219
                    else
                      if code < 8882313 then
                        217
                      else
                        215
                  else
                    if code < 8882348 then
                      213
                    else
                      if code < 8882655 then
                        211
                      else
                        209
        else
          if code < 8932227 then
            if code < 8893904 then
              if code < 8891420 then
                if code < 8891057 then
                  if code < 8882762 then
                    if code < 8882726 then
                      207
                    else
                      205
                  else
                    if code < 8882768 then
                      203
                    else
                      if code < 8882772 then
                        201
                      else
                        199
                else
                  if code < 8891079 then
                    if code < 8891061 then
                      197
                    else
                      195
                  else
                    if code < 8891096 then
                      193
                    else
                      if code < 8891403 then
                        191
                      else
                        189
              else
                if code < 8892861 then
                  if code < 8891510 then
                    if code < 8891474 then
                      187
                    else
                      185
                  else
                    if code < 8891516 then
                      183
                    else
                      if code < 8891520 then
                        181
                      else
                        179
                else
                  if code < 8892968 then
                    if code < 8892878 then
                      177
                    else
                      if code < 8892932 then
                        175
                      else
                        173
                  else
                    if code < 8892974 then
                      171
                    else
                      if code < 8892978 then
                        169
                      else
                        167
            else
              if code < 8894255 then
                if code < 8894108 then
                  if code < 8893946 then
                    if code < 8893940 then
                      165
                    else
                      163
                  else
                    if code < 8893950 then
                      161
                    else
                      if code < 8894102 then
                        159
                      else
                        157
                else
                  if code < 8894216 then
                    if code < 8894112 then
                      155
                    else
                      153
                  else
                    if code < 8894220 then
                      151
                    else
                      if code < 8894238 then
                        149
                      else
                        147
              else
                if code < 8930769 then
                  if code < 8930427 then
                    if code < 8930423 then
                      145
                    else
                      143
                  else
                    if code < 8930445 then
                      141
                    else
                      if code < 8930462 then
                        139
                      else
                        137
                else
                  if code < 8930876 then
                    if code < 8930786 then
                      135
                    else
                      if code < 8930840 then
                        133
                      else
                        131
                  else
                    if code < 8930882 then
                      129
                    else
                      if code < 8930886 then
                        127
                      else
                        125
          else
            if code < 8958584 then
              if code < 8933468 then
                if code < 8932344 then
                  if code < 8932298 then
                    if code < 8932244 then
                      123
                    else
                      121
                  else
                    if code < 8932334 then
                      119
                    else
                      if code < 8932340 then
                        117
                      else
                        115
                else
                  if code < 8933306 then
                    if code < 8933270 then
                      113
                    else
                      111
                  else
                    if code < 8933312 then
                      109
                    else
                      if code < 8933316 then
                        107
                      else
                        105
              else
                if code < 8933604 then
                  if code < 8933478 then
                    if code < 8933474 then
                      103
                    else
                      101
                  else
                    if code < 8933582 then
                      99
                    else
                      if code < 8933586 then
                        97
                      else
                        95
                else
                  if code < 8958488 then
                    if code < 8933621 then
                      93
                    else
                      if code < 8958471 then
                        91
                      else
                        89
                  else
                    if code < 8958542 then
                      87
                    else
                      if code < 8958578 then
                        85
                      else
                        83
            else
              if code < 8959848 then
                if code < 8959560 then
                  if code < 8959514 then
                    if code < 8958588 then
                      81
                    else
                      79
                  else
                    if code < 8959550 then
                      77
                    else
                      if code < 8959556 then
                        75
                      else
                        73
                else
                  if code < 8959722 then
                    if code < 8959712 then
                      71
                    else
                      if code < 8959718 then
                        69
                      else
                        67
                  else
                    if code < 8959826 then
                      65
                    else
                      if code < 8959830 then
                        63
                      else
                        61
              else
                if code < 8963934 then
                  if code < 8963888 then
                    if code < 8959865 then
                      59
                    else
                      57
                  else
                    if code < 8963924 then
                      55
                    else
                      if code < 8963930 then
                        53
                      else
                        51
                else
                  if code < 8964096 then
                    if code < 8964086 then
                      49
                    else
                      if code < 8964092 then
                        47
                      else
                        45
                  else
                    if code < 8964200 then
                      43
                    else
                      if code < 8964204 then
                        41
                      else
                        39
      else
        if code < 10252227 then
          if code < 10227727 then
            if code < 10223634 then
              if code < 8967606 then
                if code < 8967116 then
                  if code < 8967002 then
                    if code < 8964239 then
                      37
                    else
                      35
                  else
                    if code < 8967008 then
                      33
                    else
                      if code < 8967012 then
                        31
                      else
                        29
                else
                  if code < 8967138 then
                    if code < 8967120 then
                      27
                    else
                      25
                  else
                    if code < 8967155 then
                      23
                    else
                      if code < 8967602 then
                        21
                      else
                        19
              else
                if code < 8968019 then
                  if code < 8967641 then
                    if code < 8967624 then
                      17
                    else
                      15
                  else
                    if code < 8967948 then
                      13
                    else
                      if code < 8967965 then
                        11
                      else
                        9
                else
                  if code < 8968065 then
                    if code < 8968055 then
                      7
                    else
                      if code < 8968061 then
                        5
                      else
                        3
                  else
                    if code < 10223596 then
                      1
                    else
                      if code < 10223598 then
                        986
                      else
                        984
            else
              if code < 10226833 then
                if code < 10223935 then
                  if code < 10223796 then
                    if code < 10223647 then
                      982
                    else
                      980
                  else
                    if code < 10223809 then
                      978
                    else
                      if code < 10223917 then
                        976
                      else
                        974
                else
                  if code < 10223949 then
                    if code < 10223947 then
                      972
                    else
                      970
                  else
                    if code < 10226712 then
                      968
                    else
                      if code < 10226725 then
                        966
                      else
                        964
              else
                if code < 10227337 then
                  if code < 10226863 then
                    if code < 10226851 then
                      962
                    else
                      960
                  else
                    if code < 10226865 then
                      958
                    else
                      if code < 10227319 then
                        956
                      else
                        954
                else
                  if code < 10227661 then
                    if code < 10227349 then
                      952
                    else
                      if code < 10227351 then
                        950
                      else
                        948
                  else
                    if code < 10227673 then
                      946
                    else
                      if code < 10227675 then
                        944
                      else
                        942
          else
            if code < 10249189 then
              if code < 10240441 then
                if code < 10239847 then
                  if code < 10227765 then
                    if code < 10227729 then
                      940
                    else
                      938
                  else
                    if code < 10227778 then
                      936
                    else
                      if code < 10239834 then
                        934
                      else
                        932
                else
                  if code < 10239973 then
                    if code < 10239955 then
                      930
                    else
                      928
                  else
                    if code < 10239985 then
                      926
                    else
                      if code < 10239987 then
                        924
                      else
                        922
              else
                if code < 10240795 then
                  if code < 10240471 then
                    if code < 10240459 then
                      920
                    else
                      918
                  else
                    if code < 10240473 then
                      916
                    else
                      if code < 10240783 then
                        914
                      else
                        912
                else
                  if code < 10240851 then
                    if code < 10240797 then
                      910
                    else
                      if code < 10240849 then
                        908
                      else
                        906
                  else
                    if code < 10240887 then
                      904
                    else
                      if code < 10240900 then
                        902
                      else
                        900
            else
              if code < 10250989 then
                if code < 10249543 then
                  if code < 10249219 then
                    if code < 10249207 then
                      898
                    else
                      896
                  else
                    if code < 10249221 then
                      894
                    else
                      if code < 10249531 then
                        892
                      else
                        890
                else
                  if code < 10249599 then
                    if code < 10249545 then
                      888
                    else
                      if code < 10249597 then
                        886
                      else
                        884
                  else
                    if code < 10249635 then
                      882
                    else
                      if code < 10249648 then
                        880
                      else
                        878
              else
                if code < 10251093 then
                  if code < 10251003 then
                    if code < 10251001 then
                      876
                    else
                      874
                  else
                    if code < 10251055 then
                      872
                    else
                      if code < 10251057 then
                        870
                      else
                        868
                else
                  if code < 10252029 then
                    if code < 10251106 then
                      866
                    else
                      if code < 10252027 then
                        864
                      else
                        862
                  else
                    if code < 10252065 then
                      860
                    else
                      if code < 10252078 then
                        858
                      else
                        856
        else
          if code < 10488261 then
            if code < 10477083 then
              if code < 10476181 then
                if code < 10252380 then
                  if code < 10252348 then
                    if code < 10252240 then
                      854
                    else
                      852
                  else
                    if code < 10252366 then
                      850
                    else
                      if code < 10252378 then
                        848
                      else
                        846
                else
                  if code < 10476043 then
                    if code < 10476030 then
                      844
                    else
                      842
                  else
                    if code < 10476151 then
                      840
                    else
                      if code < 10476169 then
                        838
                      else
                        836
              else
                if code < 10476669 then
                  if code < 10476637 then
                    if code < 10476183 then
                      834
                    else
                      832
                  else
                    if code < 10476655 then
                      830
                    else
                      if code < 10476667 then
                        828
                      else
                        826
                else
                  if code < 10476993 then
                    if code < 10476979 then
                      824
                    else
                      if code < 10476991 then
                        822
                      else
                        820
                  else
                    if code < 10477045 then
                      818
                    else
                      if code < 10477047 then
                        816
                      else
                        814
            else
              if code < 10485831 then
                if code < 10485417 then
                  if code < 10485385 then
                    if code < 10477096 then
                      812
                    else
                      810
                  else
                    if code < 10485403 then
                      808
                    else
                      if code < 10485415 then
                        806
                      else
                        804
                else
                  if code < 10485741 then
                    if code < 10485727 then
                      802
                    else
                      if code < 10485739 then
                        800
                      else
                        798
                  else
                    if code < 10485793 then
                      796
                    else
                      if code < 10485795 then
                        794
                      else
                        792
              else
                if code < 10487251 then
                  if code < 10487185 then
                    if code < 10485844 then
                      790
                    else
                      788
                  else
                    if code < 10487197 then
                      786
                    else
                      if code < 10487199 then
                        784
                      else
                        782
                else
                  if code < 10487302 then
                    if code < 10487253 then
                      780
                    else
                      if code < 10487289 then
                        778
                      else
                        776
                  else
                    if code < 10488223 then
                      774
                    else
                      if code < 10488225 then
                        772
                      else
                        770
          else
            if code < 10526565 then
              if code < 10524781 then
                if code < 10488562 then
                  if code < 10488423 then
                    if code < 10488274 then
                      768
                    else
                      766
                  else
                    if code < 10488436 then
                      764
                    else
                      if code < 10488544 then
                        762
                      else
                        760
                else
                  if code < 10488576 then
                    if code < 10488574 then
                      758
                    else
                      756
                  else
                    if code < 10524751 then
                      754
                    else
                      if code < 10524769 then
                        752
                      else
                        750
              else
                if code < 10525159 then
                  if code < 10525093 then
                    if code < 10524783 then
                      748
                    else
                      746
                  else
                    if code < 10525105 then
                      744
                    else
                      if code < 10525107 then
                        742
                      else
                        740
                else
                  if code < 10525210 then
                    if code < 10525161 then
                      738
                    else
                      if code < 10525197 then
                        736
                      else
                        734
                  else
                    if code < 10526551 then
                      732
                    else
                      if code < 10526563 then
                        730
                      else
                        728
            else
              if code < 10527910 then
                if code < 10527589 then
                  if code < 10526619 then
                    if code < 10526617 then
                      726
                    else
                      724
                  else
                    if code < 10526655 then
                      722
                    else
                      if code < 10526668 then
                        720
                      else
                        718
                else
                  if code < 10527640 then
                    if code < 10527591 then
                      716
                    else
                      if code < 10527627 then
                        714
                      else
                        712
                  else
                    if code < 10527789 then
                      710
                    else
                      if code < 10527802 then
                        708
                      else
                        706
              else
                if code < 10552807 then
                  if code < 10527940 then
                    if code < 10527928 then
                      704
                    else
                      702
                  else
                    if code < 10527942 then
                      700
                    else
                      if code < 10552795 then
                        698
                      else
                        696
                else
                  if code < 10552863 then
                    if code < 10552809 then
                      694
                    else
                      if code < 10552861 then
                        692
                      else
                        690
                  else
                    if code < 10552899 then
                      688
                    else
                      if code < 10552912 then
                        686
                      else
                        684
    else
      if code < 12298138 then
        if code < 11587665 then
          if code < 11539065 then
            if code < 10561336 then
              if code < 10558207 then
                if code < 10554046 then
                  if code < 10553871 then
                    if code < 10553835 then
                      682
                    else
                      680
                  else
                    if code < 10553884 then
                      678
                    else
                      if code < 10554033 then
                        676
                      else
                        674
                else
                  if code < 10554172 then
                    if code < 10554154 then
                      672
                    else
                      670
                  else
                    if code < 10554184 then
                      668
                    else
                      if code < 10554186 then
                        666
                      else
                        664
              else
                if code < 10558420 then
                  if code < 10558245 then
                    if code < 10558209 then
                      662
                    else
                      660
                  else
                    if code < 10558258 then
                      658
                    else
                      if code < 10558407 then
                        656
                      else
                        654
                else
                  if code < 10558558 then
                    if code < 10558528 then
                      652
                    else
                      if code < 10558546 then
                        650
                      else
                        648
                  else
                    if code < 10558560 then
                      646
                    else
                      if code < 10561323 then
                        644
                      else
                        642
            else
              if code < 10562284 then
                if code < 10561930 then
                  if code < 10561462 then
                    if code < 10561444 then
                      640
                    else
                      638
                  else
                    if code < 10561474 then
                      636
                    else
                      if code < 10561476 then
                        634
                      else
                        632
                else
                  if code < 10561960 then
                    if code < 10561948 then
                      630
                    else
                      628
                  else
                    if code < 10561962 then
                      626
                    else
                      if code < 10562272 then
                        624
                      else
                        622
              else
                if code < 10562389 then
                  if code < 10562338 then
                    if code < 10562286 then
                      620
                    else
                      618
                  else
                    if code < 10562340 then
                      616
                    else
                      if code < 10562376 then
                        614
                      else
                        612
                else
                  if code < 11539033 then
                    if code < 11538912 then
                      610
                    else
                      if code < 11538925 then
                        608
                      else
                        606
                  else
                    if code < 11539051 then
                      604
                    else
                      if code < 11539063 then
                        602
                      else
                        600
          else
            if code < 11548713 then
              if code < 11539965 then
                if code < 11539861 then
                  if code < 11539537 then
                    if code < 11539519 then
                      598
                    else
                      596
                  else
                    if code < 11539549 then
                      594
                    else
                      if code < 11539551 then
                        592
                      else
                        590
                else
                  if code < 11539875 then
                    if code < 11539873 then
                      588
                    else
                      586
                  else
                    if code < 11539927 then
                      584
                    else
                      if code < 11539929 then
                        582
                      else
                        580
              else
                if code < 11548299 then
                  if code < 11548267 then
                    if code < 11539978 then
                      578
                    else
                      576
                  else
                    if code < 11548285 then
                      574
                    else
                      if code < 11548297 then
                        572
                      else
                        570
                else
                  if code < 11548623 then
                    if code < 11548609 then
                      568
                    else
                      if code < 11548621 then
                        566
                      else
                        564
                  else
                    if code < 11548675 then
                      562
                    else
                      if code < 11548677 then
                        560
                      else
                        558
            else
              if code < 11551143 then
                if code < 11550133 then
                  if code < 11550067 then
                    if code < 11548726 then
                      556
                    else
                      554
                  else
                    if code < 11550079 then
                      552
                    else
                      if code < 11550081 then
                        550
                      else
                        548
                else
                  if code < 11550184 then
                    if code < 11550135 then
                      546
                    else
                      if code < 11550171 then
                        544
                      else
                        542
                  else
                    if code < 11551105 then
                      540
                    else
                      if code < 11551107 then
                        538
                      else
                        536
              else
                if code < 11551444 then
                  if code < 11551305 then
                    if code < 11551156 then
                      534
                    else
                      532
                  else
                    if code < 11551318 then
                      530
                    else
                      if code < 11551426 then
                        528
                      else
                        526
                else
                  if code < 11587633 then
                    if code < 11551456 then
                      524
                    else
                      if code < 11551458 then
                        522
                      else
                        520
                  else
                    if code < 11587651 then
                      518
                    else
                      if code < 11587663 then
                        516
                      else
                        514
        else
          if code < 11621091 then
            if code < 11590792 then
              if code < 11589447 then
                if code < 11588043 then
                  if code < 11587987 then
                    if code < 11587975 then
                      512
                    else
                      510
                  else
                    if code < 11587989 then
                      508
                    else
                      if code < 11588041 then
                        506
                      else
                        504
                else
                  if code < 11588092 then
                    if code < 11588079 then
                      502
                    else
                      500
                  else
                    if code < 11589433 then
                      498
                    else
                      if code < 11589445 then
                        496
                      else
                        494
              else
                if code < 11590471 then
                  if code < 11589501 then
                    if code < 11589499 then
                      492
                    else
                      490
                  else
                    if code < 11589537 then
                      488
                    else
                      if code < 11589550 then
                        486
                      else
                        484
                else
                  if code < 11590522 then
                    if code < 11590473 then
                      482
                    else
                      if code < 11590509 then
                        480
                      else
                        478
                  else
                    if code < 11590671 then
                      476
                    else
                      if code < 11590684 then
                        474
                      else
                        472
            else
              if code < 11616715 then
                if code < 11615689 then
                  if code < 11590822 then
                    if code < 11590810 then
                      470
                    else
                      468
                  else
                    if code < 11590824 then
                      466
                    else
                      if code < 11615677 then
                        464
                      else
                        462
                else
                  if code < 11615745 then
                    if code < 11615691 then
                      460
                    else
                      if code < 11615743 then
                        458
                      else
                        456
                  else
                    if code < 11615781 then
                      454
                    else
                      if code < 11615794 then
                        452
                      else
                        450
              else
                if code < 11616928 then
                  if code < 11616753 then
                    if code < 11616717 then
                      448
                    else
                      446
                  else
                    if code < 11616766 then
                      444
                    else
                      if code < 11616915 then
                        442
                      else
                        440
                else
                  if code < 11617066 then
                    if code < 11617036 then
                      438
                    else
                      if code < 11617054 then
                        436
                      else
                        434
                  else
                    if code < 11617068 then
                      432
                    else
                      if code < 11621089 then
                        430
                      else
                        428
          else
            if code < 11625168 then
              if code < 11624218 then
                if code < 11621410 then
                  if code < 11621140 then
                    if code < 11621127 then
                      426
                    else
                      424
                  else
                    if code < 11621289 then
                      422
                    else
                      if code < 11621302 then
                        420
                      else
                        418
                else
                  if code < 11621440 then
                    if code < 11621428 then
                      416
                    else
                      414
                  else
                    if code < 11621442 then
                      412
                    else
                      if code < 11624205 then
                        410
                      else
                        408
              else
                if code < 11624812 then
                  if code < 11624344 then
                    if code < 11624326 then
                      406
                    else
                      404
                  else
                    if code < 11624356 then
                      402
                    else
                      if code < 11624358 then
                        400
                      else
                        398
                else
                  if code < 11624844 then
                    if code < 11624830 then
                      396
                    else
                      if code < 11624842 then
                        394
                      else
                        392
                  else
                    if code < 11625154 then
                      390
                    else
                      if code < 11625166 then
                        388
                      else
                        386
            else
              if code < 12296577 then
                if code < 12296221 then
                  if code < 11625222 then
                    if code < 11625220 then
                      384
                    else
                      382
                  else
                    if code < 11625258 then
                      380
                    else
                      if code < 11625271 then
                        378
                      else
                        376
                else
                  if code < 12296253 then
                    if code < 12296239 then
                      374
                    else
                      if code < 12296251 then
                        372
                      else
                        370
                  else
                    if code < 12296563 then
                      368
                    else
                      if code < 12296575 then
                        366
                      else
                        364
              else
                if code < 12298021 then
                  if code < 12296631 then
                    if code < 12296629 then
                      362
                    else
                      360
                  else
                    if code < 12296667 then
                      358
                    else
                      if code < 12296680 then
                        356
                      else
                        354
                else
                  if code < 12298087 then
                    if code < 12298033 then
                      352
                    else
                      if code < 12298035 then
                        350
                      else
                        348
                  else
                    if code < 12298089 then
                      346
                    else
                      if code < 12298125 then
                        344
                      else
                        342
      else
        if code < 12451030 then
          if code < 12332944 then
            if code < 12325354 then
              if code < 12299412 then
                if code < 12299259 then
                  if code < 12299061 then
                    if code < 12299059 then
                      340
                    else
                      338
                  else
                    if code < 12299097 then
                      336
                    else
                      if code < 12299110 then
                        334
                      else
                        332
                else
                  if code < 12299380 then
                    if code < 12299272 then
                      330
                    else
                      328
                  else
                    if code < 12299398 then
                      326
                    else
                      if code < 12299410 then
                        324
                      else
                        322
              else
                if code < 12324333 then
                  if code < 12324277 then
                    if code < 12324265 then
                      320
                    else
                      318
                  else
                    if code < 12324279 then
                      316
                    else
                      if code < 12324331 then
                        314
                      else
                        312
                else
                  if code < 12325303 then
                    if code < 12324369 then
                      310
                    else
                      if code < 12324382 then
                        308
                      else
                        306
                  else
                    if code < 12325305 then
                      304
                    else
                      if code < 12325341 then
                        302
                      else
                        300
            else
              if code < 12329728 then
                if code < 12325654 then
                  if code < 12325516 then
                    if code < 12325503 then
                      298
                    else
                      296
                  else
                    if code < 12325624 then
                      294
                    else
                      if code < 12325642 then
                        292
                      else
                        290
                else
                  if code < 12329677 then
                    if code < 12325656 then
                      288
                    else
                      286
                  else
                    if code < 12329679 then
                      284
                    else
                      if code < 12329715 then
                        282
                      else
                        280
              else
                if code < 12330028 then
                  if code < 12329890 then
                    if code < 12329877 then
                      278
                    else
                      276
                  else
                    if code < 12329998 then
                      274
                    else
                      if code < 12330016 then
                        272
                      else
                        270
                else
                  if code < 12332806 then
                    if code < 12330030 then
                      268
                    else
                      if code < 12332793 then
                        266
                      else
                        264
                  else
                    if code < 12332914 then
                      262
                    else
                      if code < 12332932 then
                        260
                      else
                        258
          else
            if code < 12443403 then
              if code < 12333810 then
                if code < 12333432 then
                  if code < 12333400 then
                    if code < 12332946 then
                      256
                    else
                      254
                  else
                    if code < 12333418 then
                      252
                    else
                      if code < 12333430 then
                        250
                      else
                        248
                else
                  if code < 12333754 then
                    if code < 12333742 then
                      246
                    else
                      244
                  else
                    if code < 12333756 then
                      242
                    else
                      if code < 12333808 then
                        240
                      else
                        238
              else
                if code < 12442377 then
                  if code < 12333859 then
                    if code < 12333846 then
                      236
                    else
                      234
                  else
                    if code < 12442363 then
                      232
                    else
                      if code < 12442375 then
                        230
                      else
                        228
                else
                  if code < 12442467 then
                    if code < 12442429 then
                      226
                    else
                      if code < 12442431 then
                        224
                      else
                        222
                  else
                    if code < 12442480 then
                      220
                    else
                      if code < 12443401 then
                        218
                      else
                        216
            else
              if code < 12447813 then
                if code < 12443722 then
                  if code < 12443452 then
                    if code < 12443439 then
                      214
                    else
                      212
                  else
                    if code < 12443601 then
                      210
                    else
                      if code < 12443614 then
                        208
                      else
                        206
                else
                  if code < 12443754 then
                    if code < 12443740 then
                      204
                    else
                      if code < 12443752 then
                        202
                      else
                        200
                  else
                    if code < 12447775 then
                      198
                    else
                      if code < 12447777 then
                        196
                      else
                        194
              else
                if code < 12448114 then
                  if code < 12447975 then
                    if code < 12447826 then
                      192
                    else
                      190
                  else
                    if code < 12447988 then
                      188
                    else
                      if code < 12448096 then
                        186
                      else
                        184
                else
                  if code < 12450891 then
                    if code < 12448126 then
                      182
                    else
                      if code < 12448128 then
                        180
                      else
                        178
                  else
                    if code < 12450904 then
                      176
                    else
                      if code < 12451012 then
                        174
                      else
                        172
        else
          if code < 12542866 then
            if code < 12526846 then
              if code < 12451906 then
                if code < 12451528 then
                  if code < 12451044 then
                    if code < 12451042 then
                      170
                    else
                      168
                  else
                    if code < 12451498 then
                      166
                    else
                      if code < 12451516 then
                        164
                      else
                        162
                else
                  if code < 12451840 then
                    if code < 12451530 then
                      160
                    else
                      158
                  else
                    if code < 12451852 then
                      156
                    else
                      if code < 12451854 then
                        154
                      else
                        152
              else
                if code < 12526509 then
                  if code < 12451944 then
                    if code < 12451908 then
                      150
                    else
                      148
                  else
                    if code < 12451957 then
                      146
                    else
                      if code < 12526507 then
                        144
                      else
                        142
                else
                  if code < 12526707 then
                    if code < 12526545 then
                      140
                    else
                      if code < 12526558 then
                        138
                      else
                        136
                  else
                    if code < 12526720 then
                      134
                    else
                      if code < 12526828 then
                        132
                      else
                        130
            else
              if code < 12530260 then
                if code < 12529744 then
                  if code < 12526860 then
                    if code < 12526858 then
                      128
                    else
                      126
                  else
                    if code < 12529623 then
                      124
                    else
                      if code < 12529636 then
                        122
                      else
                        120
                else
                  if code < 12529776 then
                    if code < 12529762 then
                      118
                    else
                      if code < 12529774 then
                        116
                      else
                        114
                  else
                    if code < 12530230 then
                      112
                    else
                      if code < 12530248 then
                        110
                      else
                        108
              else
                if code < 12530638 then
                  if code < 12530572 then
                    if code < 12530262 then
                      106
                    else
                      104
                  else
                    if code < 12530584 then
                      102
                    else
                      if code < 12530586 then
                        100
                      else
                        98
                else
                  if code < 12530689 then
                    if code < 12530640 then
                      96
                    else
                      if code < 12530676 then
                        94
                      else
                        92
                  else
                    if code < 12542745 then
                      90
                    else
                      if code < 12542758 then
                        88
                      else
                        86
          else
            if code < 12552456 then
              if code < 12543708 then
                if code < 12543370 then
                  if code < 12542896 then
                    if code < 12542884 then
                      84
                    else
                      82
                  else
                    if code < 12542898 then
                      80
                    else
                      if code < 12543352 then
                        78
                      else
                        76
                else
                  if code < 12543384 then
                    if code < 12543382 then
                      74
                    else
                      72
                  else
                    if code < 12543694 then
                      70
                    else
                      if code < 12543706 then
                        68
                      else
                        66
              else
                if code < 12552100 then
                  if code < 12543762 then
                    if code < 12543760 then
                      64
                    else
                      62
                  else
                    if code < 12543798 then
                      60
                    else
                      if code < 12543811 then
                        58
                      else
                        56
                else
                  if code < 12552132 then
                    if code < 12552118 then
                      54
                    else
                      if code < 12552130 then
                        52
                      else
                        50
                  else
                    if code < 12552442 then
                      48
                    else
                      if code < 12552454 then
                        46
                      else
                        44
            else
              if code < 12554017 then
                if code < 12553900 then
                  if code < 12552510 then
                    if code < 12552508 then
                      42
                    else
                      40
                  else
                    if code < 12552546 then
                      38
                    else
                      if code < 12552559 then
                        36
                      else
                        34
                else
                  if code < 12553966 then
                    if code < 12553912 then
                      32
                    else
                      if code < 12553914 then
                        30
                      else
                        28
                  else
                    if code < 12553968 then
                      26
                    else
                      if code < 12554004 then
                        24
                      else
                        22
              else
                if code < 12555138 then
                  if code < 12554940 then
                    if code < 12554938 then
                      20
                    else
                      18
                  else
                    if code < 12554976 then
                      16
                    else
                      if code < 12554989 then
                        14
                      else
                        12
                else
                  if code < 12555277 then
                    if code < 12555151 then
                      10
                    else
                      if code < 12555259 then
                        8
                      else
                        6
                  else
                    if code < 12555289 then
                      4
                    else
                      if code < 12555291 then
                        2
                      else
                        0

private instance (priority := 2000) (p : Option Bool → Prop) [DecidablePred p] :
    Decidable (∀ a, p a) :=
  decidable_of_iff (p none ∧ p (some false) ∧ p (some true)) (by
    constructor
    · rintro ⟨hn, hf, ht⟩ (_ | (_ | _))
      · exact hn
      · exact hf
      · exact ht
    · intro h
      exact ⟨h none, h (some false), h (some true)⟩)

-- Local maximality prunes prefixes before enumeration.
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 65536 in
private theorem catalog_pruned : ∀ a0 a1 a2 : Option Bool, TripleValid a0 a1 a2 →
    ∀ a3, TripleValid a1 a2 a3 →
    ∀ a4, TripleValid a2 a3 a4 →
    ∀ a5, TripleValid a3 a4 a5 →
    ∀ a6, TripleValid a4 a5 a6 →
    ∀ a7, TripleValid a5 a6 a7 →
    ∀ a8, TripleValid a6 a7 a8 →
    ∀ a9, TripleValid a7 a8 a9 →
    ∀ a10, TripleValid a8 a9 a10 →
    ∀ a11, TripleValid a9 a10 a11 →
    ∀ a12, TripleValid a10 a11 a12 →
    ∀ a13, TripleValid a11 a12 a13 →
    ∀ a14, TripleValid a12 a13 a14 →
    TripleValid a13 a14 a0 → TripleValid a14 a0 a1 →
    let r : Fin 15 → Option Bool :=
      ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14]
    Extends r (row (lookup (rowCode r))) := by
  intro a0 a1 a2
  rcases a0 with _ | (_ | _) <;>
    rcases a1 with _ | (_ | _) <;>
      rcases a2 with _ | (_ | _) <;> decide +kernel

theorem catalog_of_locally_maximal : ∀ r : Fin 15 → Option Bool, LocalValid r →
    (∀ c, r c = none → ∀ b, ¬LocalValid (Function.update r c (some b))) →
    ∃ i : Fin 1366, Extends r (row i) := by
  intro r hr hm
  have ht := triple_valid_of_maximal r hr hm
  have h := catalog_pruned (r 0) (r 1) (r 2) (ht 1)
    (r 3) (ht 2) (r 4) (ht 3) (r 5) (ht 4) (r 6) (ht 5)
    (r 7) (ht 6) (r 8) (ht 7) (r 9) (ht 8) (r 10) (ht 9)
    (r 11) (ht 10) (r 12) (ht 11) (r 13) (ht 12) (r 14) (ht 13) (ht 14) (ht 0)
  have heq :
      ![r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7, r 8, r 9,
        r 10, r 11, r 12, r 13, r 14] = r := by
    funext c
    fin_cases c <;> rfl
  refine ⟨lookup (rowCode r), ?_⟩
  simpa only [heq] using h

theorem catalog_completion (r : Fin 15 → Option Bool) (hr : LocalValid r) :
    ∃ i : Fin 1366, Extends r (row i) := by
  obtain ⟨s, hs, hrs, hmax⟩ := exists_locally_maximal_extension r hr
  obtain ⟨i, hsi⟩ := catalog_of_locally_maximal s hs hmax
  exact ⟨i, fun c b h ↦ hsi c b (hrs c b h)⟩

#print axioms catalog_completion

end JSP000404Research.FifteenPhase
