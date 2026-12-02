import JSP000404Research.FifteenPhaseData

/-! Proposed sparse compatible-word supports; no validity is assumed here. -/

namespace JSP000404Research.FifteenPhase.Sparse

private def supportTable (code : ℕ) : List (Fin 690) :=
  if code < 683 then
    if code < 341 then
      if code < 170 then
        if code < 85 then
          if code < 42 then
            if code < 21 then
              if code < 10 then
                if code < 5 then
                  if code < 2 then
                    if code < 1 then
                      [183, 184]
                    else
                      [505, 506]
                  else
                    if code < 3 then
                      [182, 184]
                    else
                      if code < 4 then
                        [505, 507]
                      else
                        [182, 185]
                else
                  if code < 7 then
                    if code < 6 then
                      [504, 507]
                    else
                      [180, 185]
                  else
                    if code < 8 then
                      [504, 509]
                    else
                      if code < 9 then
                        [180, 187]
                      else
                        [502, 509]
              else
                if code < 15 then
                  if code < 12 then
                    if code < 11 then
                      [181, 186, 188]
                    else
                      [501, 503, 508]
                  else
                    if code < 13 then
                      [176, 187]
                    else
                      if code < 14 then
                        [502, 513]
                      else
                        [175, 177, 186, 188]
                else
                  if code < 18 then
                    if code < 16 then
                      [501, 503, 512, 514]
                    else
                      if code < 17 then
                        [175, 179, 186]
                      else
                        [503, 510, 514]
                  else
                    if code < 19 then
                      [175, 178, 186]
                    else
                      if code < 20 then
                        [503, 511, 514]
                      else
                        [176, 192]
            else
              if code < 31 then
                if code < 26 then
                  if code < 23 then
                    if code < 22 then
                      [497, 513]
                    else
                      [175, 177, 191, 193]
                  else
                    if code < 24 then
                      [496, 498, 512, 514]
                    else
                      if code < 25 then
                        [175, 179, 191, 195]
                      else
                        [494, 498, 510, 514]
                else
                  if code < 28 then
                    if code < 27 then
                      [175, 178, 191, 194]
                    else
                      [495, 498, 511, 514]
                  else
                    if code < 29 then
                      [179, 189, 195]
                    else
                      if code < 30 then
                        [494, 500, 510]
                      else
                        [178, 189, 194]
              else
                if code < 36 then
                  if code < 33 then
                    if code < 32 then
                      [495, 500, 511]
                    else
                      [178, 190, 194]
                  else
                    if code < 34 then
                      [495, 499, 511]
                    else
                      if code < 35 then
                        [167, 192]
                      else
                        [497, 522]
                else
                  if code < 39 then
                    if code < 37 then
                      [166, 168, 191, 193]
                    else
                      if code < 38 then
                        [496, 498, 521, 523]
                      else
                        [166, 170, 191, 195]
                  else
                    if code < 40 then
                      [494, 498, 519, 523]
                    else
                      if code < 41 then
                        [166, 169, 191, 194]
                      else
                        [495, 498, 520, 523]
          else
            if code < 63 then
              if code < 52 then
                if code < 47 then
                  if code < 44 then
                    if code < 43 then
                      [164, 170, 189, 195]
                    else
                      [494, 500, 519, 525]
                  else
                    if code < 45 then
                      [164, 169, 189, 194]
                    else
                      if code < 46 then
                        [495, 500, 520, 525]
                      else
                        [165, 169, 190, 194]
                else
                  if code < 49 then
                    if code < 48 then
                      [495, 499, 520, 524]
                    else
                      [164, 174, 189]
                  else
                    if code < 50 then
                      [500, 515, 525]
                    else
                      if code < 51 then
                        [164, 173, 189]
                      else
                        [500, 516, 525]
              else
                if code < 57 then
                  if code < 54 then
                    if code < 53 then
                      [165, 173, 190]
                    else
                      [499, 516, 524]
                  else
                    if code < 55 then
                      [165, 171, 190]
                    else
                      if code < 56 then
                        [499, 518, 524]
                      else
                        [167, 208]
                else
                  if code < 60 then
                    if code < 58 then
                      [481, 522]
                    else
                      if code < 59 then
                        [166, 168, 206, 207, 209]
                      else
                        [480, 482, 483, 521, 523]
                  else
                    if code < 61 then
                      [166, 170, 206, 207, 211]
                    else
                      if code < 62 then
                        [478, 482, 483, 519, 523]
                      else
                        [166, 169, 207, 210]
            else
              if code < 74 then
                if code < 68 then
                  if code < 65 then
                    if code < 64 then
                      [479, 482, 520, 523]
                    else
                      [164, 170, 203, 204, 211]
                  else
                    if code < 66 then
                      [478, 485, 486, 519, 525]
                    else
                      if code < 67 then
                        [164, 169, 204, 210]
                      else
                        [479, 485, 520, 525]
                else
                  if code < 71 then
                    if code < 69 then
                      [165, 169, 205, 210]
                    else
                      if code < 70 then
                        [479, 484, 520, 524]
                      else
                        [164, 174, 203, 204, 214]
                  else
                    if code < 72 then
                      [475, 485, 486, 515, 525]
                    else
                      if code < 73 then
                        [164, 173, 204, 213]
                      else
                        [476, 485, 516, 525]
              else
                if code < 79 then
                  if code < 76 then
                    if code < 75 then
                      [165, 173, 205, 213]
                    else
                      [476, 484, 516, 524]
                  else
                    if code < 77 then
                      [165, 171, 205, 212]
                    else
                      if code < 78 then
                        [477, 484, 518, 524]
                      else
                        [174, 197, 198, 214]
                else
                  if code < 82 then
                    if code < 80 then
                      [475, 491, 492, 515]
                    else
                      if code < 81 then
                        [173, 198, 213]
                      else
                        [476, 491, 516]
                  else
                    if code < 83 then
                      [173, 199, 213]
                    else
                      if code < 84 then
                        [476, 490, 516]
                      else
                        [171, 199, 212]
        else
          if code < 127 then
            if code < 106 then
              if code < 95 then
                if code < 90 then
                  if code < 87 then
                    if code < 86 then
                      [477, 490, 518]
                    else
                      [171, 202, 212]
                  else
                    if code < 88 then
                      [477, 487, 518]
                    else
                      if code < 89 then
                        [172, 196, 200, 201]
                      else
                        [488, 489, 493, 517]
                else
                  if code < 92 then
                    if code < 91 then
                      [145, 208]
                    else
                      [481, 544]
                  else
                    if code < 93 then
                      [144, 206, 207, 209]
                    else
                      if code < 94 then
                        [480, 482, 483, 545]
                      else
                        [144, 147, 148, 206, 207, 211]
              else
                if code < 100 then
                  if code < 97 then
                    if code < 96 then
                      [478, 482, 483, 541, 542, 545]
                    else
                      [144, 146, 148, 207, 210]
                  else
                    if code < 98 then
                      [479, 482, 541, 543, 545]
                    else
                      if code < 99 then
                        [142, 147, 148, 203, 204, 211]
                      else
                        [478, 485, 486, 541, 542, 547]
                else
                  if code < 103 then
                    if code < 101 then
                      [142, 146, 148, 204, 210]
                    else
                      if code < 102 then
                        [479, 485, 541, 543, 547]
                      else
                        [143, 146, 205, 210]
                  else
                    if code < 104 then
                      [479, 484, 543, 546]
                    else
                      if code < 105 then
                        [142, 152, 153, 203, 204, 214]
                      else
                        [475, 485, 486, 536, 537, 547]
            else
              if code < 116 then
                if code < 111 then
                  if code < 108 then
                    if code < 107 then
                      [142, 151, 153, 204, 213]
                    else
                      [476, 485, 536, 538, 547]
                  else
                    if code < 109 then
                      [143, 151, 205, 213]
                    else
                      if code < 110 then
                        [476, 484, 538, 546]
                      else
                        [143, 149, 205, 212]
                else
                  if code < 113 then
                    if code < 112 then
                      [477, 484, 540, 546]
                    else
                      [139, 152, 153, 197, 198, 214]
                  else
                    if code < 114 then
                      [475, 491, 492, 536, 537, 550]
                    else
                      if code < 115 then
                        [139, 151, 153, 198, 213]
                      else
                        [476, 491, 536, 538, 550]
              else
                if code < 121 then
                  if code < 118 then
                    if code < 117 then
                      [140, 151, 199, 213]
                    else
                      [476, 490, 538, 549]
                  else
                    if code < 119 then
                      [140, 149, 199, 212]
                    else
                      if code < 120 then
                        [477, 490, 540, 549]
                      else
                        [141, 149, 202, 212]
                else
                  if code < 124 then
                    if code < 122 then
                      [477, 487, 540, 548]
                    else
                      if code < 123 then
                        [150, 196, 200, 201]
                      else
                        [488, 489, 493, 539]
                  else
                    if code < 125 then
                      [139, 161, 162, 197, 198]
                    else
                      if code < 126 then
                        [491, 492, 527, 528, 550]
                      else
                        [139, 160, 162, 198]
          else
            if code < 148 then
              if code < 137 then
                if code < 132 then
                  if code < 129 then
                    if code < 128 then
                      [491, 527, 529, 550]
                    else
                      [140, 160, 199]
                  else
                    if code < 130 then
                      [490, 529, 549]
                    else
                      if code < 131 then
                        [140, 158, 199]
                      else
                        [490, 531, 549]
                else
                  if code < 134 then
                    if code < 133 then
                      [141, 158, 202]
                    else
                      [487, 531, 548]
                  else
                    if code < 135 then
                      [159, 163, 196, 200, 201]
                    else
                      if code < 136 then
                        [488, 489, 493, 526, 530]
                      else
                        [141, 154, 202]
              else
                if code < 142 then
                  if code < 139 then
                    if code < 138 then
                      [487, 535, 548]
                    else
                      [155, 163, 200, 201]
                  else
                    if code < 140 then
                      [488, 489, 526, 534]
                    else
                      if code < 141 then
                        [157, 163, 200, 201]
                      else
                        [488, 489, 526, 532]
                else
                  if code < 145 then
                    if code < 143 then
                      [156, 157, 163, 201]
                    else
                      if code < 144 then
                        [488, 526, 532, 533]
                      else
                        [145, 244]
                  else
                    if code < 146 then
                      [445, 544]
                    else
                      if code < 147 then
                        [144, 243, 245]
                      else
                        [444, 446, 545]
            else
              if code < 159 then
                if code < 153 then
                  if code < 150 then
                    if code < 149 then
                      [144, 147, 148, 243, 247]
                    else
                      [442, 446, 541, 542, 545]
                  else
                    if code < 151 then
                      [144, 146, 148, 246]
                    else
                      if code < 152 then
                        [443, 541, 543, 545]
                      else
                        [142, 147, 148, 240, 241, 247]
                else
                  if code < 156 then
                    if code < 154 then
                      [442, 448, 449, 541, 542, 547]
                    else
                      if code < 155 then
                        [142, 146, 148, 239, 241, 246]
                      else
                        [443, 448, 450, 541, 543, 547]
                  else
                    if code < 157 then
                      [143, 146, 239, 242, 246]
                    else
                      if code < 158 then
                        [443, 447, 450, 543, 546]
                      else
                        [142, 152, 153, 240, 241, 250]
              else
                if code < 164 then
                  if code < 161 then
                    if code < 160 then
                      [439, 448, 449, 536, 537, 547]
                    else
                      [142, 151, 153, 239, 241, 249]
                  else
                    if code < 162 then
                      [440, 448, 450, 536, 538, 547]
                    else
                      if code < 163 then
                        [143, 151, 239, 242, 249]
                      else
                        [440, 447, 450, 538, 546]
                else
                  if code < 167 then
                    if code < 165 then
                      [143, 149, 242, 248]
                    else
                      if code < 166 then
                        [441, 447, 540, 546]
                      else
                        [139, 152, 153, 233, 234, 250]
                  else
                    if code < 168 then
                      [439, 455, 456, 536, 537, 550]
                    else
                      if code < 169 then
                        [139, 151, 153, 232, 234, 249]
                      else
                        [440, 455, 457, 536, 538, 550]
      else
        if code < 255 then
          if code < 212 then
            if code < 191 then
              if code < 180 then
                if code < 175 then
                  if code < 172 then
                    if code < 171 then
                      [140, 151, 232, 235, 249]
                    else
                      [440, 454, 457, 538, 549]
                  else
                    if code < 173 then
                      [140, 149, 235, 248]
                    else
                      if code < 174 then
                        [441, 454, 540, 549]
                      else
                        [141, 149, 237, 248]
                else
                  if code < 177 then
                    if code < 176 then
                      [441, 452, 540, 548]
                    else
                      [150, 231, 236, 238]
                  else
                    if code < 178 then
                      [451, 453, 458, 539]
                    else
                      if code < 179 then
                        [139, 161, 162, 233, 234]
                      else
                        [455, 456, 527, 528, 550]
              else
                if code < 185 then
                  if code < 182 then
                    if code < 181 then
                      [139, 160, 162, 232, 234, 255]
                    else
                      [434, 455, 457, 527, 529, 550]
                  else
                    if code < 183 then
                      [140, 160, 232, 235, 255]
                    else
                      if code < 184 then
                        [434, 454, 457, 529, 549]
                      else
                        [140, 158, 235, 254]
                else
                  if code < 188 then
                    if code < 186 then
                      [435, 454, 531, 549]
                    else
                      if code < 187 then
                        [141, 158, 237, 254]
                      else
                        [435, 452, 531, 548]
                  else
                    if code < 189 then
                      [159, 163, 231, 236, 238]
                    else
                      if code < 190 then
                        [451, 453, 458, 526, 530]
                      else
                        [141, 154, 237, 251]
            else
              if code < 201 then
                if code < 196 then
                  if code < 193 then
                    if code < 192 then
                      [438, 452, 535, 548]
                    else
                      [155, 163, 236, 238, 252]
                  else
                    if code < 194 then
                      [437, 451, 453, 526, 534]
                    else
                      if code < 195 then
                        [157, 163, 236, 253]
                      else
                        [436, 453, 526, 532]
                else
                  if code < 198 then
                    if code < 197 then
                      [156, 157, 163, 236]
                    else
                      [453, 526, 532, 533]
                  else
                    if code < 199 then
                      [161, 162, 219, 220]
                    else
                      if code < 200 then
                        [469, 470, 527, 528]
                      else
                        [160, 162, 218, 220, 255]
              else
                if code < 206 then
                  if code < 203 then
                    if code < 202 then
                      [434, 469, 471, 527, 529]
                    else
                      [160, 218, 221, 255]
                  else
                    if code < 204 then
                      [434, 468, 471, 529]
                    else
                      if code < 205 then
                        [158, 221, 254]
                      else
                        [435, 468, 531]
                else
                  if code < 209 then
                    if code < 207 then
                      [158, 223, 254]
                    else
                      if code < 208 then
                        [435, 466, 531]
                      else
                        [159, 163, 217, 222, 224]
                  else
                    if code < 210 then
                      [465, 467, 472, 526, 530]
                    else
                      if code < 211 then
                        [154, 223, 251]
                      else
                        [438, 466, 535]
          else
            if code < 233 then
              if code < 222 then
                if code < 217 then
                  if code < 214 then
                    if code < 213 then
                      [155, 163, 222, 224, 252]
                    else
                      [437, 465, 467, 526, 534]
                  else
                    if code < 215 then
                      [157, 163, 216, 222, 253]
                    else
                      if code < 216 then
                        [436, 467, 473, 526, 532]
                      else
                        [156, 157, 163, 215, 222]
                else
                  if code < 219 then
                    if code < 218 then
                      [467, 474, 526, 532, 533]
                    else
                      [154, 229, 251]
                  else
                    if code < 220 then
                      [438, 460, 535]
                    else
                      if code < 221 then
                        [155, 228, 230, 252]
                      else
                        [437, 459, 461, 534]
              else
                if code < 227 then
                  if code < 224 then
                    if code < 223 then
                      [157, 216, 228, 253]
                    else
                      [436, 461, 473, 532]
                  else
                    if code < 225 then
                      [156, 157, 215, 228]
                    else
                      if code < 226 then
                        [461, 474, 532, 533]
                      else
                        [157, 216, 226, 253]
                else
                  if code < 230 then
                    if code < 228 then
                      [436, 463, 473, 532]
                    else
                      if code < 229 then
                        [156, 157, 215, 225]
                      else
                        [464, 474, 532, 533]
                  else
                    if code < 231 then
                      [156, 215, 225, 227]
                    else
                      if code < 232 then
                        [462, 464, 474, 533]
                      else
                        [100, 244]
            else
              if code < 244 then
                if code < 238 then
                  if code < 235 then
                    if code < 234 then
                      [445, 589]
                    else
                      [99, 243, 245]
                  else
                    if code < 236 then
                      [444, 446, 590]
                    else
                      if code < 237 then
                        [99, 101, 243, 247]
                      else
                        [442, 446, 588, 590]
                else
                  if code < 241 then
                    if code < 239 then
                      [99, 101, 246]
                    else
                      if code < 240 then
                        [443, 588, 590]
                      else
                        [97, 101, 240, 241, 247]
                  else
                    if code < 242 then
                      [442, 448, 449, 588, 592]
                    else
                      if code < 243 then
                        [97, 101, 239, 241, 246]
                      else
                        [443, 448, 450, 588, 592]
              else
                if code < 249 then
                  if code < 246 then
                    if code < 245 then
                      [98, 239, 242, 246]
                    else
                      [443, 447, 450, 591]
                  else
                    if code < 247 then
                      [97, 105, 106, 240, 241, 250]
                    else
                      if code < 248 then
                        [439, 448, 449, 583, 584, 592]
                      else
                        [97, 104, 106, 239, 241, 249]
                else
                  if code < 252 then
                    if code < 250 then
                      [440, 448, 450, 583, 585, 592]
                    else
                      if code < 251 then
                        [98, 104, 107, 239, 242, 249]
                      else
                        [440, 447, 450, 582, 585, 591]
                  else
                    if code < 253 then
                      [98, 102, 107, 242, 248]
                    else
                      if code < 254 then
                        [441, 447, 582, 587, 591]
                      else
                        [94, 105, 106, 233, 234, 250]
        else
          if code < 298 then
            if code < 276 then
              if code < 265 then
                if code < 260 then
                  if code < 257 then
                    if code < 256 then
                      [439, 455, 456, 583, 584, 595]
                    else
                      [94, 104, 106, 232, 234, 249]
                  else
                    if code < 258 then
                      [440, 455, 457, 583, 585, 595]
                    else
                      if code < 259 then
                        [95, 104, 107, 232, 235, 249]
                      else
                        [440, 454, 457, 582, 585, 594]
                else
                  if code < 262 then
                    if code < 261 then
                      [95, 102, 107, 235, 248]
                    else
                      [441, 454, 582, 587, 594]
                  else
                    if code < 263 then
                      [96, 102, 237, 248]
                    else
                      if code < 264 then
                        [441, 452, 587, 593]
                      else
                        [103, 231, 236, 238]
              else
                if code < 270 then
                  if code < 267 then
                    if code < 266 then
                      [451, 453, 458, 586]
                    else
                      [94, 113, 114, 233, 234]
                  else
                    if code < 268 then
                      [455, 456, 575, 576, 595]
                    else
                      if code < 269 then
                        [94, 112, 114, 232, 234, 255]
                      else
                        [434, 455, 457, 575, 577, 595]
                else
                  if code < 273 then
                    if code < 271 then
                      [95, 112, 115, 232, 235, 255]
                    else
                      if code < 272 then
                        [434, 454, 457, 574, 577, 594]
                      else
                        [95, 111, 115, 235, 254]
                  else
                    if code < 274 then
                      [435, 454, 574, 578, 594]
                    else
                      if code < 275 then
                        [96, 111, 237, 254]
                      else
                        [435, 452, 578, 593]
            else
              if code < 287 then
                if code < 281 then
                  if code < 278 then
                    if code < 277 then
                      [116, 231, 236, 238]
                    else
                      [451, 453, 458, 573]
                  else
                    if code < 279 then
                      [96, 109, 237, 251]
                    else
                      if code < 280 then
                        [438, 452, 580, 593]
                      else
                        [108, 116, 236, 238, 252]
                else
                  if code < 284 then
                    if code < 282 then
                      [437, 451, 453, 573, 581]
                    else
                      if code < 283 then
                        [108, 116, 236, 253]
                      else
                        [436, 453, 573, 581]
                  else
                    if code < 285 then
                      [108, 110, 116, 236]
                    else
                      if code < 286 then
                        [453, 573, 579, 581]
                      else
                        [113, 114, 219, 220]
              else
                if code < 292 then
                  if code < 289 then
                    if code < 288 then
                      [469, 470, 575, 576]
                    else
                      [112, 114, 218, 220, 255]
                  else
                    if code < 290 then
                      [434, 469, 471, 575, 577]
                    else
                      if code < 291 then
                        [89, 112, 115, 218, 221, 255]
                      else
                        [434, 468, 471, 574, 577, 600]
                else
                  if code < 295 then
                    if code < 293 then
                      [89, 111, 115, 221, 254]
                    else
                      if code < 294 then
                        [435, 468, 574, 578, 600]
                      else
                        [90, 111, 223, 254]
                  else
                    if code < 296 then
                      [435, 466, 578, 599]
                    else
                      if code < 297 then
                        [116, 217, 222, 224]
                      else
                        [465, 467, 472, 573]
          else
            if code < 319 then
              if code < 308 then
                if code < 303 then
                  if code < 300 then
                    if code < 299 then
                      [90, 109, 223, 251]
                    else
                      [438, 466, 580, 599]
                  else
                    if code < 301 then
                      [108, 116, 222, 224, 252]
                    else
                      if code < 302 then
                        [437, 465, 467, 573, 581]
                      else
                        [108, 116, 216, 222, 253]
                else
                  if code < 305 then
                    if code < 304 then
                      [436, 467, 473, 573, 581]
                    else
                      [108, 110, 116, 215, 222]
                  else
                    if code < 306 then
                      [467, 474, 573, 579, 581]
                    else
                      if code < 307 then
                        [93, 109, 229, 251]
                      else
                        [438, 460, 580, 596]
              else
                if code < 313 then
                  if code < 310 then
                    if code < 309 then
                      [92, 108, 228, 230, 252]
                    else
                      [437, 459, 461, 581, 597]
                  else
                    if code < 311 then
                      [92, 108, 216, 228, 253]
                    else
                      if code < 312 then
                        [436, 461, 473, 581, 597]
                      else
                        [92, 108, 110, 215, 228]
                else
                  if code < 316 then
                    if code < 314 then
                      [461, 474, 579, 581, 597]
                    else
                      if code < 315 then
                        [91, 216, 226, 253]
                      else
                        [436, 463, 473, 598]
                  else
                    if code < 317 then
                      [91, 110, 215, 225]
                    else
                      if code < 318 then
                        [464, 474, 579, 598]
                      else
                        [110, 215, 225, 227]
            else
              if code < 330 then
                if code < 324 then
                  if code < 321 then
                    if code < 320 then
                      [462, 464, 474, 579]
                    else
                      [133, 134, 219, 220]
                  else
                    if code < 322 then
                      [469, 470, 555, 556]
                    else
                      if code < 323 then
                        [132, 134, 218, 220]
                      else
                        [469, 471, 555, 557]
                else
                  if code < 327 then
                    if code < 325 then
                      [89, 132, 135, 218, 221]
                    else
                      if code < 326 then
                        [468, 471, 554, 557, 600]
                      else
                        [89, 131, 135, 221]
                  else
                    if code < 328 then
                      [468, 554, 558, 600]
                    else
                      if code < 329 then
                        [90, 131, 223]
                      else
                        [466, 558, 599]
              else
                if code < 335 then
                  if code < 332 then
                    if code < 331 then
                      [136, 217, 222, 224]
                    else
                      [465, 467, 472, 553]
                  else
                    if code < 333 then
                      [90, 127, 223]
                    else
                      if code < 334 then
                        [466, 562, 599]
                      else
                        [126, 128, 136, 222, 224]
                else
                  if code < 338 then
                    if code < 336 then
                      [465, 467, 553, 561, 563]
                    else
                      if code < 337 then
                        [126, 130, 136, 216, 222]
                      else
                        [467, 473, 553, 559, 563]
                  else
                    if code < 339 then
                      [126, 129, 136, 215, 222]
                    else
                      if code < 340 then
                        [467, 474, 553, 560, 563]
                      else
                        [93, 127, 229]
    else
      if code < 512 then
        if code < 426 then
          if code < 383 then
            if code < 362 then
              if code < 351 then
                if code < 346 then
                  if code < 343 then
                    if code < 342 then
                      [460, 562, 596]
                    else
                      [92, 126, 128, 228, 230]
                  else
                    if code < 344 then
                      [459, 461, 561, 563, 597]
                    else
                      if code < 345 then
                        [92, 126, 130, 216, 228]
                      else
                        [461, 473, 559, 563, 597]
                else
                  if code < 348 then
                    if code < 347 then
                      [92, 126, 129, 215, 228]
                    else
                      [461, 474, 560, 563, 597]
                  else
                    if code < 349 then
                      [91, 130, 137, 216, 226]
                    else
                      if code < 350 then
                        [463, 473, 552, 559, 598]
                      else
                        [91, 129, 137, 215, 225]
              else
                if code < 356 then
                  if code < 353 then
                    if code < 352 then
                      [464, 474, 552, 560, 598]
                    else
                      [129, 138, 215, 225, 227]
                  else
                    if code < 354 then
                      [462, 464, 474, 551, 560]
                    else
                      if code < 355 then
                        [93, 118, 229]
                      else
                        [460, 571, 596]
                else
                  if code < 359 then
                    if code < 357 then
                      [92, 117, 119, 228, 230]
                    else
                      if code < 358 then
                        [459, 461, 570, 572, 597]
                      else
                        [92, 117, 121, 228]
                  else
                    if code < 360 then
                      [461, 568, 572, 597]
                    else
                      if code < 361 then
                        [92, 117, 120, 228]
                      else
                        [461, 569, 572, 597]
            else
              if code < 372 then
                if code < 367 then
                  if code < 364 then
                    if code < 363 then
                      [91, 121, 137, 226]
                    else
                      [463, 552, 568, 598]
                  else
                    if code < 365 then
                      [91, 120, 137, 225]
                    else
                      if code < 366 then
                        [464, 552, 569, 598]
                      else
                        [120, 138, 225, 227]
                else
                  if code < 369 then
                    if code < 368 then
                      [462, 464, 551, 569]
                    else
                      [91, 124, 137, 226]
                  else
                    if code < 370 then
                      [463, 552, 565, 598]
                    else
                      if code < 371 then
                        [91, 124, 137, 225]
                      else
                        [464, 552, 565, 598]
              else
                if code < 377 then
                  if code < 374 then
                    if code < 373 then
                      [125, 138, 225, 227]
                    else
                      [462, 464, 551, 564]
                  else
                    if code < 375 then
                      [122, 125, 138, 227]
                    else
                      if code < 376 then
                        [462, 551, 564, 567]
                      else
                        [100, 322]
                else
                  if code < 380 then
                    if code < 378 then
                      [367, 589]
                    else
                      if code < 379 then
                        [99, 321, 323]
                      else
                        [366, 368, 590]
                  else
                    if code < 381 then
                      [99, 101, 321, 325]
                    else
                      if code < 382 then
                        [364, 368, 588, 590]
                      else
                        [99, 101, 324]
          else
            if code < 404 then
              if code < 393 then
                if code < 388 then
                  if code < 385 then
                    if code < 384 then
                      [365, 588, 590]
                    else
                      [97, 101, 320, 325]
                  else
                    if code < 386 then
                      [364, 369, 588, 592]
                    else
                      if code < 387 then
                        [97, 101, 319, 324]
                      else
                        [365, 370, 588, 592]
                else
                  if code < 390 then
                    if code < 389 then
                      [98, 319, 324]
                    else
                      [365, 370, 591]
                  else
                    if code < 391 then
                      [97, 105, 106, 320, 329]
                    else
                      if code < 392 then
                        [360, 369, 583, 584, 592]
                      else
                        [97, 104, 106, 319, 328]
              else
                if code < 398 then
                  if code < 395 then
                    if code < 394 then
                      [361, 370, 583, 585, 592]
                    else
                      [98, 104, 107, 319, 328]
                  else
                    if code < 396 then
                      [361, 370, 582, 585, 591]
                    else
                      if code < 397 then
                        [98, 102, 107, 326]
                      else
                        [363, 582, 587, 591]
                else
                  if code < 401 then
                    if code < 399 then
                      [94, 105, 106, 313, 314, 329]
                    else
                      if code < 400 then
                        [360, 375, 376, 583, 584, 595]
                      else
                        [94, 104, 106, 312, 314, 328]
                  else
                    if code < 402 then
                      [361, 375, 377, 583, 585, 595]
                    else
                      if code < 403 then
                        [95, 104, 107, 312, 315, 328]
                      else
                        [361, 374, 377, 582, 585, 594]
            else
              if code < 415 then
                if code < 409 then
                  if code < 406 then
                    if code < 405 then
                      [95, 102, 107, 311, 315, 326]
                    else
                      [363, 374, 378, 582, 587, 594]
                  else
                    if code < 407 then
                      [96, 102, 311, 317, 326]
                    else
                      if code < 408 then
                        [363, 372, 378, 587, 593]
                      else
                        [103, 316, 318, 327]
                else
                  if code < 412 then
                    if code < 410 then
                      [362, 371, 373, 586]
                    else
                      if code < 411 then
                        [94, 113, 114, 313, 314]
                      else
                        [375, 376, 575, 576, 595]
                  else
                    if code < 413 then
                      [94, 112, 114, 312, 314, 335]
                    else
                      if code < 414 then
                        [354, 375, 377, 575, 577, 595]
                      else
                        [95, 112, 115, 312, 315, 335]
              else
                if code < 420 then
                  if code < 417 then
                    if code < 416 then
                      [354, 374, 377, 574, 577, 594]
                    else
                      [95, 111, 115, 311, 315, 333]
                  else
                    if code < 418 then
                      [356, 374, 378, 574, 578, 594]
                    else
                      if code < 419 then
                        [96, 111, 311, 317, 333]
                      else
                        [356, 372, 378, 578, 593]
                else
                  if code < 423 then
                    if code < 421 then
                      [116, 316, 318, 334]
                    else
                      if code < 422 then
                        [355, 371, 373, 573]
                      else
                        [96, 109, 317, 330]
                  else
                    if code < 424 then
                      [359, 372, 580, 593]
                    else
                      if code < 425 then
                        [108, 116, 316, 318, 331]
                      else
                        [358, 371, 373, 573, 581]
        else
          if code < 469 then
            if code < 447 then
              if code < 436 then
                if code < 431 then
                  if code < 428 then
                    if code < 427 then
                      [108, 116, 316, 332]
                    else
                      [357, 373, 573, 581]
                  else
                    if code < 429 then
                      [108, 110, 116, 316]
                    else
                      if code < 430 then
                        [373, 573, 579, 581]
                      else
                        [113, 114, 299, 300]
                else
                  if code < 433 then
                    if code < 432 then
                      [389, 390, 575, 576]
                    else
                      [112, 114, 298, 300, 335]
                  else
                    if code < 434 then
                      [354, 389, 391, 575, 577]
                    else
                      if code < 435 then
                        [89, 112, 115, 298, 301, 335]
                      else
                        [354, 388, 391, 574, 577, 600]
              else
                if code < 441 then
                  if code < 438 then
                    if code < 437 then
                      [89, 111, 115, 297, 301, 333]
                    else
                      [356, 388, 392, 574, 578, 600]
                  else
                    if code < 439 then
                      [90, 111, 297, 303, 333]
                    else
                      if code < 440 then
                        [356, 386, 392, 578, 599]
                      else
                        [116, 302, 304, 334]
                else
                  if code < 444 then
                    if code < 442 then
                      [355, 385, 387, 573]
                    else
                      if code < 443 then
                        [90, 109, 303, 330]
                      else
                        [359, 386, 580, 599]
                  else
                    if code < 445 then
                      [108, 116, 302, 304, 331]
                    else
                      if code < 446 then
                        [358, 385, 387, 573, 581]
                      else
                        [108, 116, 296, 302, 332]
            else
              if code < 458 then
                if code < 452 then
                  if code < 449 then
                    if code < 448 then
                      [357, 387, 393, 573, 581]
                    else
                      [108, 110, 116, 295]
                  else
                    if code < 450 then
                      [394, 573, 579, 581]
                    else
                      if code < 451 then
                        [93, 109, 308, 330]
                      else
                        [359, 381, 580, 596]
                else
                  if code < 455 then
                    if code < 453 then
                      [92, 108, 307, 309, 331]
                    else
                      if code < 454 then
                        [358, 380, 382, 581, 597]
                      else
                        [92, 108, 296, 307, 332]
                  else
                    if code < 456 then
                      [357, 382, 393, 581, 597]
                    else
                      if code < 457 then
                        [92, 108, 110, 295, 310]
                      else
                        [379, 394, 579, 581, 597]
              else
                if code < 463 then
                  if code < 460 then
                    if code < 459 then
                      [91, 296, 305, 332]
                    else
                      [357, 384, 393, 598]
                  else
                    if code < 461 then
                      [91, 110, 295, 310]
                    else
                      if code < 462 then
                        [379, 394, 579, 598]
                      else
                        [110, 295, 306, 310]
                else
                  if code < 466 then
                    if code < 464 then
                      [379, 383, 394, 579]
                    else
                      if code < 465 then
                        [133, 134, 299, 300]
                      else
                        [389, 390, 555, 556]
                  else
                    if code < 467 then
                      [132, 134, 298, 300]
                    else
                      if code < 468 then
                        [389, 391, 555, 557]
                      else
                        [89, 132, 135, 298, 301]
          else
            if code < 490 then
              if code < 479 then
                if code < 474 then
                  if code < 471 then
                    if code < 470 then
                      [388, 391, 554, 557, 600]
                    else
                      [89, 131, 135, 297, 301, 343]
                  else
                    if code < 472 then
                      [346, 388, 392, 554, 558, 600]
                    else
                      if code < 473 then
                        [90, 131, 297, 303, 343]
                      else
                        [346, 386, 392, 558, 599]
                else
                  if code < 476 then
                    if code < 475 then
                      [136, 302, 304, 344]
                    else
                      [345, 385, 387, 553]
                  else
                    if code < 477 then
                      [90, 127, 303, 342]
                    else
                      if code < 478 then
                        [347, 386, 562, 599]
                      else
                        [126, 128, 136, 302, 304]
              else
                if code < 484 then
                  if code < 481 then
                    if code < 480 then
                      [385, 387, 553, 561, 563]
                    else
                      [126, 130, 136, 296, 302]
                  else
                    if code < 482 then
                      [387, 393, 553, 559, 563]
                    else
                      if code < 483 then
                        [126, 129, 136, 295]
                      else
                        [394, 553, 560, 563]
                else
                  if code < 487 then
                    if code < 485 then
                      [93, 127, 308, 342]
                    else
                      if code < 486 then
                        [347, 381, 562, 596]
                      else
                        [92, 126, 128, 307, 309]
                  else
                    if code < 488 then
                      [380, 382, 561, 563, 597]
                    else
                      if code < 489 then
                        [92, 126, 130, 296, 307]
                      else
                        [382, 393, 559, 563, 597]
            else
              if code < 501 then
                if code < 495 then
                  if code < 492 then
                    if code < 491 then
                      [92, 126, 129, 295, 310]
                    else
                      [379, 394, 560, 563, 597]
                  else
                    if code < 493 then
                      [91, 130, 137, 296, 305]
                    else
                      if code < 494 then
                        [384, 393, 552, 559, 598]
                      else
                        [91, 129, 137, 295, 310]
                else
                  if code < 498 then
                    if code < 496 then
                      [379, 394, 552, 560, 598]
                    else
                      if code < 497 then
                        [129, 138, 295, 306, 310]
                      else
                        [379, 383, 394, 551, 560]
                  else
                    if code < 499 then
                      [93, 118, 308, 336]
                    else
                      if code < 500 then
                        [353, 381, 571, 596]
                      else
                        [92, 117, 119, 307, 309]
              else
                if code < 506 then
                  if code < 503 then
                    if code < 502 then
                      [380, 382, 570, 572, 597]
                    else
                      [92, 117, 121, 307, 338]
                  else
                    if code < 504 then
                      [351, 382, 568, 572, 597]
                    else
                      if code < 505 then
                        [92, 117, 120, 310, 337]
                      else
                        [352, 379, 569, 572, 597]
                else
                  if code < 509 then
                    if code < 507 then
                      [91, 121, 137, 305, 338]
                    else
                      if code < 508 then
                        [351, 384, 552, 568, 598]
                      else
                        [91, 120, 137, 310, 337]
                  else
                    if code < 510 then
                      [352, 379, 552, 569, 598]
                    else
                      if code < 511 then
                        [120, 138, 306, 310, 337]
                      else
                        [352, 379, 383, 551, 569]
      else
        if code < 597 then
          if code < 554 then
            if code < 533 then
              if code < 522 then
                if code < 517 then
                  if code < 514 then
                    if code < 513 then
                      [91, 124, 137, 305, 341]
                    else
                      [348, 384, 552, 565, 598]
                  else
                    if code < 515 then
                      [91, 124, 137, 340]
                    else
                      if code < 516 then
                        [349, 552, 565, 598]
                      else
                        [125, 138, 306, 340]
                else
                  if code < 519 then
                    if code < 518 then
                      [349, 383, 551, 564]
                    else
                      [122, 125, 138, 306]
                  else
                    if code < 520 then
                      [383, 551, 564, 567]
                    else
                      if code < 521 then
                        [133, 134, 266, 267]
                      else
                        [422, 423, 555, 556]
              else
                if code < 527 then
                  if code < 524 then
                    if code < 523 then
                      [132, 134, 265, 267]
                    else
                      [422, 424, 555, 557]
                  else
                    if code < 525 then
                      [132, 135, 265, 268]
                    else
                      if code < 526 then
                        [421, 424, 554, 557]
                      else
                        [131, 135, 263, 268, 343]
                else
                  if code < 530 then
                    if code < 528 then
                      [346, 421, 426, 554, 558]
                    else
                      if code < 529 then
                        [131, 263, 270, 343]
                      else
                        [346, 419, 426, 558]
                  else
                    if code < 531 then
                      [136, 264, 269, 344]
                    else
                      if code < 532 then
                        [345, 420, 425, 553]
                      else
                        [127, 270, 342]
            else
              if code < 543 then
                if code < 538 then
                  if code < 535 then
                    if code < 534 then
                      [347, 419, 562]
                    else
                      [126, 128, 136, 260, 269]
                  else
                    if code < 536 then
                      [420, 429, 553, 561, 563]
                    else
                      if code < 537 then
                        [126, 130, 136, 262, 269]
                      else
                        [420, 427, 553, 559, 563]
                else
                  if code < 540 then
                    if code < 539 then
                      [126, 129, 136, 261]
                    else
                      [428, 553, 560, 563]
                  else
                    if code < 541 then
                      [127, 276, 342]
                    else
                      if code < 542 then
                        [347, 413, 562]
                      else
                        [126, 128, 260, 274, 275]
              else
                if code < 548 then
                  if code < 545 then
                    if code < 544 then
                      [414, 415, 429, 561, 563]
                    else
                      [126, 130, 262, 274, 275]
                  else
                    if code < 546 then
                      [414, 415, 427, 559, 563]
                    else
                      if code < 547 then
                        [126, 129, 261, 275, 277]
                      else
                        [412, 414, 428, 560, 563]
                else
                  if code < 551 then
                    if code < 549 then
                      [130, 137, 262, 271, 272]
                    else
                      if code < 550 then
                        [417, 418, 427, 552, 559]
                      else
                        [129, 137, 261, 272, 277]
                  else
                    if code < 552 then
                      [412, 417, 428, 552, 560]
                    else
                      if code < 553 then
                        [129, 138, 261, 273, 277]
                      else
                        [412, 416, 428, 551, 560]
          else
            if code < 575 then
              if code < 564 then
                if code < 559 then
                  if code < 556 then
                    if code < 555 then
                      [118, 276, 336]
                    else
                      [353, 413, 571]
                  else
                    if code < 557 then
                      [117, 119, 256, 274, 275]
                    else
                      if code < 558 then
                        [414, 415, 433, 570, 572]
                      else
                        [117, 121, 274, 275, 338]
                else
                  if code < 561 then
                    if code < 560 then
                      [351, 414, 415, 568, 572]
                    else
                      [117, 120, 275, 277, 337]
                  else
                    if code < 562 then
                      [352, 412, 414, 569, 572]
                    else
                      if code < 563 then
                        [121, 137, 271, 272, 338]
                      else
                        [351, 417, 418, 552, 568]
              else
                if code < 569 then
                  if code < 566 then
                    if code < 565 then
                      [120, 137, 272, 277, 337]
                    else
                      [352, 412, 417, 552, 569]
                  else
                    if code < 567 then
                      [120, 138, 273, 277, 337]
                    else
                      if code < 568 then
                        [352, 412, 416, 551, 569]
                      else
                        [124, 137, 271, 272, 341]
                else
                  if code < 572 then
                    if code < 570 then
                      [348, 417, 418, 552, 565]
                    else
                      if code < 571 then
                        [124, 137, 259, 272, 340]
                      else
                        [349, 417, 430, 552, 565]
                  else
                    if code < 573 then
                      [125, 138, 259, 273, 340]
                    else
                      if code < 574 then
                        [349, 416, 430, 551, 564]
                      else
                        [122, 125, 138, 257, 273]
            else
              if code < 586 then
                if code < 580 then
                  if code < 577 then
                    if code < 576 then
                      [416, 432, 551, 564, 567]
                    else
                      [118, 289, 336]
                  else
                    if code < 578 then
                      [353, 400, 571]
                    else
                      if code < 579 then
                        [117, 119, 256, 288, 290]
                      else
                        [399, 401, 433, 570, 572]
                else
                  if code < 583 then
                    if code < 581 then
                      [117, 121, 288, 292, 338]
                    else
                      if code < 582 then
                        [351, 397, 401, 568, 572]
                      else
                        [117, 120, 288, 291, 337]
                  else
                    if code < 584 then
                      [352, 398, 401, 569, 572]
                    else
                      if code < 585 then
                        [121, 286, 292, 338]
                      else
                        [351, 397, 403, 568]
              else
                if code < 591 then
                  if code < 588 then
                    if code < 587 then
                      [120, 286, 291, 337]
                    else
                      [352, 398, 403, 569]
                  else
                    if code < 589 then
                      [120, 287, 291, 337]
                    else
                      if code < 590 then
                        [352, 398, 402, 569]
                      else
                        [124, 286, 294, 341]
                else
                  if code < 594 then
                    if code < 592 then
                      [348, 395, 403, 565]
                    else
                      if code < 593 then
                        [124, 259, 286, 340]
                      else
                        [349, 403, 430, 565]
                  else
                    if code < 595 then
                      [125, 259, 287, 340]
                    else
                      if code < 596 then
                        [349, 402, 430, 564]
                      else
                        [122, 125, 257, 287]
        else
          if code < 640 then
            if code < 618 then
              if code < 607 then
                if code < 602 then
                  if code < 599 then
                    if code < 598 then
                      [402, 432, 564, 567]
                    else
                      [124, 281, 294, 341]
                  else
                    if code < 600 then
                      [348, 395, 408, 565]
                    else
                      if code < 601 then
                        [124, 259, 280, 340]
                      else
                        [349, 409, 430, 565]
                else
                  if code < 604 then
                    if code < 603 then
                      [125, 259, 280, 340]
                    else
                      [349, 409, 430, 564]
                  else
                    if code < 605 then
                      [122, 125, 257, 278]
                    else
                      if code < 606 then
                        [411, 432, 564, 567]
                      else
                        [122, 257, 278, 284]
              else
                if code < 612 then
                  if code < 609 then
                    if code < 608 then
                      [405, 411, 432, 567]
                    else
                      [123, 258, 279, 282, 283, 285, 293, 339]
                  else
                    if code < 610 then
                      [350, 396, 404, 406, 407, 410, 431, 566]
                    else
                      if code < 611 then
                        [22, 322]
                      else
                        [367, 667]
                else
                  if code < 615 then
                    if code < 613 then
                      [21, 321, 323]
                    else
                      if code < 614 then
                        [366, 368, 668]
                      else
                        [21, 23, 321, 325]
                  else
                    if code < 616 then
                      [364, 368, 666, 668]
                    else
                      if code < 617 then
                        [21, 23, 324]
                      else
                        [365, 666, 668]
            else
              if code < 629 then
                if code < 623 then
                  if code < 620 then
                    if code < 619 then
                      [19, 23, 320, 325]
                    else
                      [364, 369, 666, 670]
                  else
                    if code < 621 then
                      [19, 23, 319, 324]
                    else
                      if code < 622 then
                        [365, 370, 666, 670]
                      else
                        [20, 319, 324]
                else
                  if code < 626 then
                    if code < 624 then
                      [365, 370, 669]
                    else
                      if code < 625 then
                        [19, 24, 320, 329]
                      else
                        [360, 369, 665, 670]
                  else
                    if code < 627 then
                      [19, 24, 319, 328]
                    else
                      if code < 628 then
                        [361, 370, 665, 670]
                      else
                        [20, 25, 319, 328]
              else
                if code < 634 then
                  if code < 631 then
                    if code < 630 then
                      [361, 370, 664, 669]
                    else
                      [20, 25, 326]
                  else
                    if code < 632 then
                      [363, 664, 669]
                    else
                      if code < 633 then
                        [15, 24, 313, 314, 329]
                      else
                        [360, 375, 376, 665, 674]
                else
                  if code < 637 then
                    if code < 635 then
                      [15, 24, 312, 314, 328]
                    else
                      if code < 636 then
                        [361, 375, 377, 665, 674]
                      else
                        [16, 25, 312, 315, 328]
                  else
                    if code < 638 then
                      [361, 374, 377, 664, 673]
                    else
                      if code < 639 then
                        [16, 25, 311, 315, 326]
                      else
                        [363, 374, 378, 664, 673]
          else
            if code < 661 then
              if code < 650 then
                if code < 645 then
                  if code < 642 then
                    if code < 641 then
                      [18, 311, 317, 326]
                    else
                      [363, 372, 378, 671]
                  else
                    if code < 643 then
                      [17, 316, 318, 327]
                    else
                      if code < 644 then
                        [362, 371, 373, 672]
                      else
                        [15, 31, 313, 314]
                else
                  if code < 647 then
                    if code < 646 then
                      [375, 376, 658, 674]
                    else
                      [15, 30, 31, 312, 314, 335]
                  else
                    if code < 648 then
                      [354, 375, 377, 658, 659, 674]
                    else
                      if code < 649 then
                        [16, 30, 32, 312, 315, 335]
                      else
                        [354, 374, 377, 657, 659, 673]
              else
                if code < 655 then
                  if code < 652 then
                    if code < 651 then
                      [16, 29, 32, 311, 315, 333]
                    else
                      [356, 374, 378, 657, 660, 673]
                  else
                    if code < 653 then
                      [18, 29, 33, 311, 317, 333]
                    else
                      if code < 654 then
                        [356, 372, 378, 656, 660, 671]
                      else
                        [17, 316, 318, 334]
                else
                  if code < 658 then
                    if code < 656 then
                      [355, 371, 373, 672]
                    else
                      if code < 657 then
                        [18, 27, 33, 317, 330]
                      else
                        [359, 372, 656, 662, 671]
                  else
                    if code < 659 then
                      [17, 26, 316, 318, 331]
                    else
                      if code < 660 then
                        [358, 371, 373, 663, 672]
                      else
                        [17, 26, 316, 332]
            else
              if code < 672 then
                if code < 666 then
                  if code < 663 then
                    if code < 662 then
                      [357, 373, 663, 672]
                    else
                      [17, 26, 28, 316]
                  else
                    if code < 664 then
                      [373, 661, 663, 672]
                    else
                      if code < 665 then
                        [31, 299, 300]
                      else
                        [389, 390, 658]
                else
                  if code < 669 then
                    if code < 667 then
                      [30, 31, 298, 300, 335]
                    else
                      if code < 668 then
                        [354, 389, 391, 658, 659]
                      else
                        [9, 30, 32, 298, 301, 335]
                  else
                    if code < 670 then
                      [354, 388, 391, 657, 659, 680]
                    else
                      if code < 671 then
                        [9, 29, 32, 297, 301, 333]
                      else
                        [356, 388, 392, 657, 660, 680]
              else
                if code < 677 then
                  if code < 674 then
                    if code < 673 then
                      [11, 29, 33, 297, 303, 333]
                    else
                      [356, 386, 392, 656, 660, 678]
                  else
                    if code < 675 then
                      [10, 302, 304, 334]
                    else
                      if code < 676 then
                        [355, 385, 387, 679]
                      else
                        [11, 27, 33, 303, 330]
                else
                  if code < 680 then
                    if code < 678 then
                      [359, 386, 656, 662, 678]
                    else
                      if code < 679 then
                        [10, 26, 302, 304, 331]
                      else
                        [358, 385, 387, 663, 679]
                  else
                    if code < 681 then
                      [10, 26, 296, 302, 332]
                    else
                      if code < 682 then
                        [357, 387, 393, 663, 679]
                      else
                        [10, 26, 28, 295]
  else
    if code < 1024 then
      if code < 853 then
        if code < 768 then
          if code < 725 then
            if code < 704 then
              if code < 693 then
                if code < 688 then
                  if code < 685 then
                    if code < 684 then
                      [394, 661, 663, 679]
                    else
                      [14, 27, 308, 330]
                  else
                    if code < 686 then
                      [359, 381, 662, 675]
                    else
                      if code < 687 then
                        [13, 26, 307, 309, 331]
                      else
                        [358, 380, 382, 663, 676]
                else
                  if code < 690 then
                    if code < 689 then
                      [13, 26, 296, 307, 332]
                    else
                      [357, 382, 393, 663, 676]
                  else
                    if code < 691 then
                      [13, 26, 28, 295, 310]
                    else
                      if code < 692 then
                        [379, 394, 661, 663, 676]
                      else
                        [12, 296, 305, 332]
              else
                if code < 698 then
                  if code < 695 then
                    if code < 694 then
                      [357, 384, 393, 677]
                    else
                      [12, 28, 295, 310]
                  else
                    if code < 696 then
                      [379, 394, 661, 677]
                    else
                      if code < 697 then
                        [28, 295, 306, 310]
                      else
                        [379, 383, 394, 661]
                else
                  if code < 701 then
                    if code < 699 then
                      [45, 299, 300]
                    else
                      if code < 700 then
                        [389, 390, 644]
                      else
                        [44, 45, 298, 300]
                  else
                    if code < 702 then
                      [389, 391, 644, 645]
                    else
                      if code < 703 then
                        [9, 44, 46, 298, 301]
                      else
                        [388, 391, 643, 645, 680]
            else
              if code < 714 then
                if code < 709 then
                  if code < 706 then
                    if code < 705 then
                      [9, 43, 46, 297, 301, 343]
                    else
                      [346, 388, 392, 643, 646, 680]
                  else
                    if code < 707 then
                      [11, 43, 47, 297, 303, 343]
                    else
                      if code < 708 then
                        [346, 386, 392, 642, 646, 678]
                      else
                        [10, 302, 304, 344]
                else
                  if code < 711 then
                    if code < 710 then
                      [345, 385, 387, 679]
                    else
                      [11, 41, 47, 303, 342]
                  else
                    if code < 712 then
                      [347, 386, 642, 648, 678]
                    else
                      if code < 713 then
                        [10, 40, 302, 304]
                      else
                        [385, 387, 649, 679]
              else
                if code < 719 then
                  if code < 716 then
                    if code < 715 then
                      [10, 40, 42, 296, 302]
                    else
                      [387, 393, 647, 649, 679]
                  else
                    if code < 717 then
                      [10, 40, 42, 295]
                    else
                      if code < 718 then
                        [394, 647, 649, 679]
                      else
                        [14, 41, 308, 342]
                else
                  if code < 722 then
                    if code < 720 then
                      [347, 381, 648, 675]
                    else
                      if code < 721 then
                        [13, 40, 307, 309]
                      else
                        [380, 382, 649, 676]
                  else
                    if code < 723 then
                      [13, 40, 42, 296, 307]
                    else
                      if code < 724 then
                        [382, 393, 647, 649, 676]
                      else
                        [13, 40, 42, 295, 310]
          else
            if code < 746 then
              if code < 735 then
                if code < 730 then
                  if code < 727 then
                    if code < 726 then
                      [379, 394, 647, 649, 676]
                    else
                      [12, 42, 48, 296, 305]
                  else
                    if code < 728 then
                      [384, 393, 641, 647, 677]
                    else
                      if code < 729 then
                        [12, 42, 48, 295, 310]
                      else
                        [379, 394, 641, 647, 677]
                else
                  if code < 732 then
                    if code < 731 then
                      [49, 295, 306, 310]
                    else
                      [379, 383, 394, 640]
                  else
                    if code < 733 then
                      [14, 36, 308, 336]
                    else
                      if code < 734 then
                        [353, 381, 653, 675]
                      else
                        [13, 35, 307, 309]
              else
                if code < 740 then
                  if code < 737 then
                    if code < 736 then
                      [380, 382, 654, 676]
                    else
                      [13, 35, 37, 307, 338]
                  else
                    if code < 738 then
                      [351, 382, 652, 654, 676]
                    else
                      if code < 739 then
                        [13, 35, 37, 310, 337]
                      else
                        [352, 379, 652, 654, 676]
                else
                  if code < 743 then
                    if code < 741 then
                      [12, 37, 48, 305, 338]
                    else
                      if code < 742 then
                        [351, 384, 641, 652, 677]
                      else
                        [12, 37, 48, 310, 337]
                  else
                    if code < 744 then
                      [352, 379, 641, 652, 677]
                    else
                      if code < 745 then
                        [34, 49, 306, 310, 337]
                      else
                        [352, 379, 383, 640, 655]
            else
              if code < 757 then
                if code < 751 then
                  if code < 748 then
                    if code < 747 then
                      [12, 39, 48, 305, 341]
                    else
                      [348, 384, 641, 650, 677]
                  else
                    if code < 749 then
                      [12, 39, 48, 340]
                    else
                      if code < 750 then
                        [349, 641, 650, 677]
                      else
                        [34, 49, 306, 340]
                else
                  if code < 754 then
                    if code < 752 then
                      [349, 383, 640, 655]
                    else
                      if code < 753 then
                        [34, 38, 49, 306]
                      else
                        [383, 640, 651, 655]
                  else
                    if code < 755 then
                      [45, 266, 267]
                    else
                      if code < 756 then
                        [422, 423, 644]
                      else
                        [44, 45, 265, 267]
              else
                if code < 762 then
                  if code < 759 then
                    if code < 758 then
                      [422, 424, 644, 645]
                    else
                      [44, 46, 265, 268]
                  else
                    if code < 760 then
                      [421, 424, 643, 645]
                    else
                      if code < 761 then
                        [43, 46, 263, 268, 343]
                      else
                        [346, 421, 426, 643, 646]
                else
                  if code < 765 then
                    if code < 763 then
                      [1, 43, 47, 263, 270, 343]
                    else
                      if code < 764 then
                        [346, 419, 426, 642, 646, 688]
                      else
                        [0, 264, 269, 344]
                  else
                    if code < 766 then
                      [345, 420, 425, 689]
                    else
                      if code < 767 then
                        [1, 41, 47, 270, 342]
                      else
                        [347, 419, 642, 648, 688]
        else
          if code < 810 then
            if code < 789 then
              if code < 778 then
                if code < 773 then
                  if code < 770 then
                    if code < 769 then
                      [0, 40, 260, 269]
                    else
                      [420, 429, 649, 689]
                  else
                    if code < 771 then
                      [0, 40, 42, 262, 269]
                    else
                      if code < 772 then
                        [420, 427, 647, 649, 689]
                      else
                        [0, 40, 42, 261]
                else
                  if code < 775 then
                    if code < 774 then
                      [428, 647, 649, 689]
                    else
                      [2, 41, 276, 342]
                  else
                    if code < 776 then
                      [347, 413, 648, 687]
                    else
                      if code < 777 then
                        [40, 260, 274, 275]
                      else
                        [414, 415, 429, 649]
              else
                if code < 783 then
                  if code < 780 then
                    if code < 779 then
                      [40, 42, 262, 274, 275]
                    else
                      [414, 415, 427, 647, 649]
                  else
                    if code < 781 then
                      [40, 42, 261, 275, 277]
                    else
                      if code < 782 then
                        [412, 414, 428, 647, 649]
                      else
                        [42, 48, 262, 271, 272]
                else
                  if code < 786 then
                    if code < 784 then
                      [417, 418, 427, 641, 647]
                    else
                      if code < 785 then
                        [42, 48, 261, 272, 277]
                      else
                        [412, 417, 428, 641, 647]
                  else
                    if code < 787 then
                      [49, 261, 273, 277]
                    else
                      if code < 788 then
                        [412, 416, 428, 640]
                      else
                        [2, 36, 276, 336]
            else
              if code < 799 then
                if code < 794 then
                  if code < 791 then
                    if code < 790 then
                      [353, 413, 653, 687]
                    else
                      [35, 256, 274, 275]
                  else
                    if code < 792 then
                      [414, 415, 433, 654]
                    else
                      if code < 793 then
                        [35, 37, 274, 275, 338]
                      else
                        [351, 414, 415, 652, 654]
                else
                  if code < 796 then
                    if code < 795 then
                      [35, 37, 275, 277, 337]
                    else
                      [352, 412, 414, 652, 654]
                  else
                    if code < 797 then
                      [37, 48, 271, 272, 338]
                    else
                      if code < 798 then
                        [351, 417, 418, 641, 652]
                      else
                        [37, 48, 272, 277, 337]
              else
                if code < 804 then
                  if code < 801 then
                    if code < 800 then
                      [352, 412, 417, 641, 652]
                    else
                      [34, 49, 273, 277, 337]
                  else
                    if code < 802 then
                      [352, 412, 416, 640, 655]
                    else
                      if code < 803 then
                        [39, 48, 271, 272, 341]
                      else
                        [348, 417, 418, 641, 650]
                else
                  if code < 807 then
                    if code < 805 then
                      [39, 48, 259, 272, 340]
                    else
                      if code < 806 then
                        [349, 417, 430, 641, 650]
                      else
                        [34, 49, 259, 273, 340]
                  else
                    if code < 808 then
                      [349, 416, 430, 640, 655]
                    else
                      if code < 809 then
                        [34, 38, 49, 257, 273]
                      else
                        [416, 432, 640, 651, 655]
          else
            if code < 831 then
              if code < 820 then
                if code < 815 then
                  if code < 812 then
                    if code < 811 then
                      [8, 36, 289, 336]
                    else
                      [353, 400, 653, 681]
                  else
                    if code < 813 then
                      [35, 256, 288, 290]
                    else
                      if code < 814 then
                        [399, 401, 433, 654]
                      else
                        [35, 37, 288, 292, 338]
                else
                  if code < 817 then
                    if code < 816 then
                      [351, 397, 401, 652, 654]
                    else
                      [35, 37, 288, 291, 337]
                  else
                    if code < 818 then
                      [352, 398, 401, 652, 654]
                    else
                      if code < 819 then
                        [6, 37, 286, 292, 338]
                      else
                        [351, 397, 403, 652, 683]
              else
                if code < 825 then
                  if code < 822 then
                    if code < 821 then
                      [6, 37, 286, 291, 337]
                    else
                      [352, 398, 403, 652, 683]
                  else
                    if code < 823 then
                      [7, 34, 287, 291, 337]
                    else
                      if code < 824 then
                        [352, 398, 402, 655, 682]
                      else
                        [6, 39, 286, 294, 341]
                else
                  if code < 828 then
                    if code < 826 then
                      [348, 395, 403, 650, 683]
                    else
                      if code < 827 then
                        [6, 39, 259, 286, 340]
                      else
                        [349, 403, 430, 650, 683]
                  else
                    if code < 829 then
                      [7, 34, 259, 287, 340]
                    else
                      if code < 830 then
                        [349, 402, 430, 655, 682]
                      else
                        [7, 34, 38, 257, 287]
            else
              if code < 842 then
                if code < 836 then
                  if code < 833 then
                    if code < 832 then
                      [402, 432, 651, 655, 682]
                    else
                      [3, 39, 281, 294, 341]
                  else
                    if code < 834 then
                      [348, 395, 408, 650, 686]
                    else
                      if code < 835 then
                        [3, 39, 259, 280, 340]
                      else
                        [349, 409, 430, 650, 686]
                else
                  if code < 839 then
                    if code < 837 then
                      [4, 259, 280, 340]
                    else
                      if code < 838 then
                        [349, 409, 430, 685]
                      else
                        [4, 38, 257, 278]
                  else
                    if code < 840 then
                      [411, 432, 651, 685]
                    else
                      if code < 841 then
                        [38, 257, 278, 284]
                      else
                        [405, 411, 432, 651]
              else
                if code < 847 then
                  if code < 844 then
                    if code < 843 then
                      [5, 258, 279, 282, 283, 285, 293, 339]
                    else
                      [350, 396, 404, 406, 407, 410, 431, 684]
                  else
                    if code < 845 then
                      [78, 266, 267]
                    else
                      if code < 846 then
                        [422, 423, 611]
                      else
                        [77, 78, 265, 267]
                else
                  if code < 850 then
                    if code < 848 then
                      [422, 424, 611, 612]
                    else
                      if code < 849 then
                        [77, 79, 265, 268]
                      else
                        [421, 424, 610, 612]
                  else
                    if code < 851 then
                      [76, 79, 263, 268]
                    else
                      if code < 852 then
                        [421, 426, 610, 613]
                      else
                        [1, 76, 81, 263, 270]
      else
        if code < 938 then
          if code < 895 then
            if code < 874 then
              if code < 863 then
                if code < 858 then
                  if code < 855 then
                    if code < 854 then
                      [419, 426, 608, 613, 688]
                    else
                      [0, 80, 264, 269]
                  else
                    if code < 856 then
                      [420, 425, 609, 689]
                    else
                      if code < 857 then
                        [1, 74, 81, 270]
                      else
                        [419, 608, 615, 688]
                else
                  if code < 860 then
                    if code < 859 then
                      [0, 80, 260, 269]
                    else
                      [420, 429, 609, 689]
                  else
                    if code < 861 then
                      [0, 75, 80, 262, 269]
                    else
                      if code < 862 then
                        [420, 427, 609, 614, 689]
                      else
                        [0, 75, 80, 261]
              else
                if code < 868 then
                  if code < 865 then
                    if code < 864 then
                      [428, 609, 614, 689]
                    else
                      [2, 74, 276]
                  else
                    if code < 866 then
                      [413, 615, 687]
                    else
                      if code < 867 then
                        [84, 260, 274, 275]
                      else
                        [414, 415, 429, 605]
                else
                  if code < 871 then
                    if code < 869 then
                      [75, 84, 262, 274, 275]
                    else
                      if code < 870 then
                        [414, 415, 427, 605, 614]
                      else
                        [75, 84, 261, 275, 277]
                  else
                    if code < 872 then
                      [412, 414, 428, 605, 614]
                    else
                      if code < 873 then
                        [75, 82, 262, 271, 272]
                      else
                        [417, 418, 427, 607, 614]
            else
              if code < 884 then
                if code < 879 then
                  if code < 876 then
                    if code < 875 then
                      [75, 82, 261, 272, 277]
                    else
                      [412, 417, 428, 607, 614]
                  else
                    if code < 877 then
                      [83, 261, 273, 277]
                    else
                      if code < 878 then
                        [412, 416, 428, 606]
                      else
                        [2, 68, 276]
                else
                  if code < 881 then
                    if code < 880 then
                      [413, 621, 687]
                    else
                      [84, 256, 274, 275]
                  else
                    if code < 882 then
                      [414, 415, 433, 605]
                    else
                      if code < 883 then
                        [70, 84, 274, 275]
                      else
                        [414, 415, 605, 619]
              else
                if code < 889 then
                  if code < 886 then
                    if code < 885 then
                      [69, 70, 84, 275, 277]
                    else
                      [412, 414, 605, 619, 620]
                  else
                    if code < 887 then
                      [70, 82, 271, 272]
                    else
                      if code < 888 then
                        [417, 418, 607, 619]
                      else
                        [69, 70, 82, 272, 277]
                else
                  if code < 892 then
                    if code < 890 then
                      [412, 417, 607, 619, 620]
                    else
                      if code < 891 then
                        [67, 69, 83, 273, 277]
                      else
                        [412, 416, 606, 620, 622]
                  else
                    if code < 893 then
                      [73, 82, 271, 272]
                    else
                      if code < 894 then
                        [417, 418, 607, 616]
                      else
                        [72, 73, 82, 259, 272]
          else
            if code < 916 then
              if code < 905 then
                if code < 900 then
                  if code < 897 then
                    if code < 896 then
                      [417, 430, 607, 616, 617]
                    else
                      [67, 72, 83, 259, 273]
                  else
                    if code < 898 then
                      [416, 430, 606, 617, 622]
                    else
                      if code < 899 then
                        [67, 71, 83, 257, 273]
                      else
                        [416, 432, 606, 618, 622]
                else
                  if code < 902 then
                    if code < 901 then
                      [8, 68, 289]
                    else
                      [400, 621, 681]
                  else
                    if code < 903 then
                      [88, 256, 288, 290]
                    else
                      if code < 904 then
                        [399, 401, 433, 601]
                      else
                        [70, 88, 288, 292]
              else
                if code < 910 then
                  if code < 907 then
                    if code < 906 then
                      [397, 401, 601, 619]
                    else
                      [69, 70, 88, 288, 291]
                  else
                    if code < 908 then
                      [398, 401, 601, 619, 620]
                    else
                      if code < 909 then
                        [6, 70, 286, 292]
                      else
                        [397, 403, 619, 683]
                else
                  if code < 913 then
                    if code < 911 then
                      [6, 69, 70, 286, 291]
                    else
                      if code < 912 then
                        [398, 403, 619, 620, 683]
                      else
                        [7, 67, 69, 287, 291]
                  else
                    if code < 914 then
                      [398, 402, 620, 622, 682]
                    else
                      if code < 915 then
                        [6, 73, 286, 294]
                      else
                        [395, 403, 616, 683]
            else
              if code < 927 then
                if code < 921 then
                  if code < 918 then
                    if code < 917 then
                      [6, 72, 73, 259, 286]
                    else
                      [403, 430, 616, 617, 683]
                  else
                    if code < 919 then
                      [7, 67, 72, 259, 287]
                    else
                      if code < 920 then
                        [402, 430, 617, 622, 682]
                      else
                        [7, 67, 71, 257, 287]
                else
                  if code < 924 then
                    if code < 922 then
                      [402, 432, 618, 622, 682]
                    else
                      if code < 923 then
                        [3, 73, 281, 294]
                      else
                        [395, 408, 616, 686]
                  else
                    if code < 925 then
                      [3, 72, 73, 259, 280]
                    else
                      if code < 926 then
                        [409, 430, 616, 617, 686]
                      else
                        [4, 72, 85, 259, 280]
              else
                if code < 932 then
                  if code < 929 then
                    if code < 928 then
                      [409, 430, 604, 617, 685]
                    else
                      [4, 71, 85, 257, 278]
                  else
                    if code < 930 then
                      [411, 432, 604, 618, 685]
                    else
                      if code < 931 then
                        [71, 87, 257, 278, 284]
                      else
                        [405, 411, 432, 602, 618]
                else
                  if code < 935 then
                    if code < 933 then
                      [5, 86, 258, 279, 282, 283, 285, 293]
                    else
                      if code < 934 then
                        [396, 404, 406, 407, 410, 431, 603, 684]
                      else
                        [8, 55, 289]
                  else
                    if code < 936 then
                      [400, 634, 681]
                    else
                      if code < 937 then
                        [54, 88, 288, 290]
                      else
                        [399, 401, 601, 635]
        else
          if code < 981 then
            if code < 959 then
              if code < 948 then
                if code < 943 then
                  if code < 940 then
                    if code < 939 then
                      [54, 88, 288, 292]
                    else
                      [397, 401, 601, 635]
                  else
                    if code < 941 then
                      [54, 56, 88, 288, 291]
                    else
                      if code < 942 then
                        [398, 401, 601, 633, 635]
                      else
                        [6, 52, 286, 292]
                else
                  if code < 945 then
                    if code < 944 then
                      [397, 403, 637, 683]
                    else
                      [6, 52, 56, 286, 291]
                  else
                    if code < 946 then
                      [398, 403, 633, 637, 683]
                    else
                      if code < 947 then
                        [7, 53, 56, 287, 291]
                      else
                        [398, 402, 633, 636, 682]
              else
                if code < 953 then
                  if code < 950 then
                    if code < 949 then
                      [6, 52, 286, 294]
                    else
                      [395, 403, 637, 683]
                  else
                    if code < 951 then
                      [6, 52, 58, 286]
                    else
                      if code < 952 then
                        [403, 631, 637, 683]
                      else
                        [7, 53, 58, 287]
                else
                  if code < 956 then
                    if code < 954 then
                      [402, 631, 636, 682]
                    else
                      if code < 955 then
                        [7, 53, 57, 287]
                      else
                        [402, 632, 636, 682]
                  else
                    if code < 957 then
                      [3, 50, 281, 294]
                    else
                      if code < 958 then
                        [395, 408, 639, 686]
                      else
                        [3, 50, 58, 280]
            else
              if code < 970 then
                if code < 964 then
                  if code < 961 then
                    if code < 960 then
                      [409, 631, 639, 686]
                    else
                      [4, 58, 85, 280]
                  else
                    if code < 962 then
                      [409, 604, 631, 685]
                    else
                      if code < 963 then
                        [4, 57, 85, 278]
                      else
                        [411, 604, 632, 685]
                else
                  if code < 967 then
                    if code < 965 then
                      [57, 87, 278, 284]
                    else
                      if code < 966 then
                        [405, 411, 602, 632]
                      else
                        [5, 51, 86, 279, 282, 283, 285, 293]
                  else
                    if code < 968 then
                      [396, 404, 406, 407, 410, 603, 638, 684]
                    else
                      if code < 969 then
                        [3, 50, 63, 281]
                      else
                        [408, 626, 639, 686]
              else
                if code < 975 then
                  if code < 972 then
                    if code < 971 then
                      [3, 50, 63, 280]
                    else
                      [409, 626, 639, 686]
                  else
                    if code < 973 then
                      [4, 64, 85, 280]
                    else
                      if code < 974 then
                        [409, 604, 625, 685]
                      else
                        [4, 64, 85, 278]
                else
                  if code < 978 then
                    if code < 976 then
                      [411, 604, 625, 685]
                    else
                      if code < 977 then
                        [66, 87, 278, 284]
                      else
                        [405, 411, 602, 623]
                  else
                    if code < 979 then
                      [5, 51, 65, 86, 279, 282, 283, 285]
                    else
                      if code < 980 then
                        [404, 406, 407, 410, 603, 624, 638, 684]
                      else
                        [60, 66, 87, 284]
          else
            if code < 1002 then
              if code < 991 then
                if code < 986 then
                  if code < 983 then
                    if code < 982 then
                      [405, 602, 623, 629]
                    else
                      [5, 51, 59, 65, 86, 282, 283, 285]
                  else
                    if code < 984 then
                      [404, 406, 407, 603, 624, 630, 638, 684]
                    else
                      if code < 985 then
                        [5, 51, 59, 62, 65, 86, 282, 283]
                      else
                        [406, 407, 603, 624, 627, 630, 638, 684]
                else
                  if code < 988 then
                    if code < 987 then
                      [5, 51, 59, 61, 62, 65, 86, 283]
                    else
                      [406, 603, 624, 627, 628, 630, 638, 684]
                  else
                    if code < 989 then
                      [22, 506]
                    else
                      if code < 990 then
                        [183, 667]
                      else
                        [21, 23, 508]
              else
                if code < 996 then
                  if code < 993 then
                    if code < 992 then
                      [181, 666, 668]
                    else
                      [19, 23, 501, 508]
                  else
                    if code < 994 then
                      [181, 188, 666, 670]
                    else
                      if code < 995 then
                        [20, 501, 508]
                      else
                        [181, 188, 669]
                else
                  if code < 999 then
                    if code < 997 then
                      [19, 24, 501, 512]
                    else
                      if code < 998 then
                        [177, 188, 665, 670]
                      else
                        [20, 25, 501, 512]
                  else
                    if code < 1000 then
                      [177, 188, 664, 669]
                    else
                      if code < 1001 then
                        [20, 25, 510]
                      else
                        [179, 664, 669]
            else
              if code < 1013 then
                if code < 1007 then
                  if code < 1004 then
                    if code < 1003 then
                      [15, 24, 496, 512]
                    else
                      [177, 193, 665, 674]
                  else
                    if code < 1005 then
                      [16, 25, 496, 512]
                    else
                      if code < 1006 then
                        [177, 193, 664, 673]
                      else
                        [16, 25, 494, 510]
                else
                  if code < 1010 then
                    if code < 1008 then
                      [179, 195, 664, 673]
                    else
                      if code < 1009 then
                        [18, 494, 510]
                      else
                        [179, 195, 671]
                  else
                    if code < 1011 then
                      [15, 30, 31, 496, 521]
                    else
                      if code < 1012 then
                        [168, 193, 658, 659, 674]
                      else
                        [16, 30, 32, 496, 521]
              else
                if code < 1018 then
                  if code < 1015 then
                    if code < 1014 then
                      [168, 193, 657, 659, 673]
                    else
                      [16, 29, 32, 494, 519]
                  else
                    if code < 1016 then
                      [170, 195, 657, 660, 673]
                    else
                      if code < 1017 then
                        [18, 29, 33, 494, 519]
                      else
                        [170, 195, 656, 660, 671]
                else
                  if code < 1021 then
                    if code < 1019 then
                      [18, 27, 33, 515]
                    else
                      if code < 1020 then
                        [174, 656, 662, 671]
                      else
                        [17, 26, 28, 517]
                  else
                    if code < 1022 then
                      [172, 661, 663, 672]
                    else
                      if code < 1023 then
                        [30, 31, 480, 521]
                      else
                        [168, 209, 658, 659]
    else
      if code < 1195 then
        if code < 1109 then
          if code < 1066 then
            if code < 1045 then
              if code < 1034 then
                if code < 1029 then
                  if code < 1026 then
                    if code < 1025 then
                      [9, 30, 32, 480, 483, 521]
                    else
                      [168, 206, 209, 657, 659, 680]
                  else
                    if code < 1027 then
                      [9, 29, 32, 478, 483, 519]
                    else
                      if code < 1028 then
                        [170, 206, 211, 657, 660, 680]
                      else
                        [11, 29, 33, 478, 486, 519]
                else
                  if code < 1031 then
                    if code < 1030 then
                      [170, 203, 211, 656, 660, 678]
                    else
                      [11, 27, 33, 475, 486, 515]
                  else
                    if code < 1032 then
                      [174, 203, 214, 656, 662, 678]
                    else
                      if code < 1033 then
                        [10, 26, 28, 517]
                      else
                        [172, 661, 663, 679]
              else
                if code < 1039 then
                  if code < 1036 then
                    if code < 1035 then
                      [14, 27, 475, 492, 515]
                    else
                      [174, 197, 214, 662, 675]
                  else
                    if code < 1037 then
                      [13, 26, 28, 493, 517]
                    else
                      if code < 1038 then
                        [172, 196, 661, 663, 676]
                      else
                        [12, 28, 493, 517]
                else
                  if code < 1042 then
                    if code < 1040 then
                      [172, 196, 661, 677]
                    else
                      if code < 1041 then
                        [28, 489, 493, 517]
                      else
                        [172, 196, 200, 661]
                  else
                    if code < 1043 then
                      [44, 45, 480]
                    else
                      if code < 1044 then
                        [209, 644, 645]
                      else
                        [9, 44, 46, 480, 483]
            else
              if code < 1055 then
                if code < 1050 then
                  if code < 1047 then
                    if code < 1046 then
                      [206, 209, 643, 645, 680]
                    else
                      [9, 43, 46, 478, 483, 542]
                  else
                    if code < 1048 then
                      [147, 206, 211, 643, 646, 680]
                    else
                      if code < 1049 then
                        [11, 43, 47, 478, 486, 542]
                      else
                        [147, 203, 211, 642, 646, 678]
                else
                  if code < 1052 then
                    if code < 1051 then
                      [11, 41, 47, 475, 486, 537]
                    else
                      [152, 203, 214, 642, 648, 678]
                  else
                    if code < 1053 then
                      [10, 40, 42, 539]
                    else
                      if code < 1054 then
                        [150, 647, 649, 679]
                      else
                        [14, 41, 475, 492, 537]
              else
                if code < 1060 then
                  if code < 1057 then
                    if code < 1056 then
                      [152, 197, 214, 648, 675]
                    else
                      [13, 40, 42, 493, 539]
                  else
                    if code < 1058 then
                      [150, 196, 647, 649, 676]
                    else
                      if code < 1059 then
                        [12, 42, 48, 493, 539]
                      else
                        [150, 196, 641, 647, 677]
                else
                  if code < 1063 then
                    if code < 1061 then
                      [49, 489, 493, 539]
                    else
                      if code < 1062 then
                        [150, 196, 200, 640]
                      else
                        [14, 36, 492, 528]
                  else
                    if code < 1064 then
                      [161, 197, 653, 675]
                    else
                      if code < 1065 then
                        [13, 35, 37, 493, 530]
                      else
                        [159, 196, 652, 654, 676]
          else
            if code < 1087 then
              if code < 1076 then
                if code < 1071 then
                  if code < 1068 then
                    if code < 1067 then
                      [12, 37, 48, 493, 530]
                    else
                      [159, 196, 641, 652, 677]
                  else
                    if code < 1069 then
                      [34, 49, 489, 493, 530]
                    else
                      if code < 1070 then
                        [159, 196, 200, 640, 655]
                      else
                        [12, 39, 48, 534]
                else
                  if code < 1073 then
                    if code < 1072 then
                      [155, 641, 650, 677]
                    else
                      [34, 49, 489, 534]
                  else
                    if code < 1074 then
                      [155, 200, 640, 655]
                    else
                      if code < 1075 then
                        [34, 38, 49, 489]
                      else
                        [200, 640, 651, 655]
              else
                if code < 1081 then
                  if code < 1078 then
                    if code < 1077 then
                      [44, 45, 444]
                    else
                      [245, 644, 645]
                  else
                    if code < 1079 then
                      [44, 46, 444, 446]
                    else
                      if code < 1080 then
                        [243, 245, 643, 645]
                      else
                        [43, 46, 442, 446, 542]
                else
                  if code < 1084 then
                    if code < 1082 then
                      [147, 243, 247, 643, 646]
                    else
                      if code < 1083 then
                        [1, 43, 47, 442, 449, 542]
                      else
                        [147, 240, 247, 642, 646, 688]
                  else
                    if code < 1085 then
                      [1, 41, 47, 439, 449, 537]
                    else
                      if code < 1086 then
                        [152, 240, 250, 642, 648, 688]
                      else
                        [0, 40, 42, 539]
            else
              if code < 1098 then
                if code < 1092 then
                  if code < 1089 then
                    if code < 1088 then
                      [150, 647, 649, 689]
                    else
                      [2, 41, 439, 456, 537]
                  else
                    if code < 1090 then
                      [152, 233, 250, 648, 687]
                    else
                      if code < 1091 then
                        [40, 42, 458, 539]
                      else
                        [150, 231, 647, 649]
                else
                  if code < 1095 then
                    if code < 1093 then
                      [42, 48, 451, 458, 539]
                    else
                      if code < 1094 then
                        [150, 231, 238, 641, 647]
                      else
                        [49, 451, 458, 539]
                  else
                    if code < 1096 then
                      [150, 231, 238, 640]
                    else
                      if code < 1097 then
                        [2, 36, 456, 528]
                      else
                        [161, 233, 653, 687]
              else
                if code < 1103 then
                  if code < 1100 then
                    if code < 1099 then
                      [35, 37, 458, 530]
                    else
                      [159, 231, 652, 654]
                  else
                    if code < 1101 then
                      [37, 48, 451, 458, 530]
                    else
                      if code < 1102 then
                        [159, 231, 238, 641, 652]
                      else
                        [34, 49, 451, 458, 530]
                else
                  if code < 1106 then
                    if code < 1104 then
                      [159, 231, 238, 640, 655]
                    else
                      if code < 1105 then
                        [39, 48, 437, 451, 534]
                      else
                        [155, 238, 252, 641, 650]
                  else
                    if code < 1107 then
                      [34, 49, 437, 451, 534]
                    else
                      if code < 1108 then
                        [155, 238, 252, 640, 655]
                      else
                        [34, 38, 49, 436]
        else
          if code < 1152 then
            if code < 1130 then
              if code < 1119 then
                if code < 1114 then
                  if code < 1111 then
                    if code < 1110 then
                      [253, 640, 651, 655]
                    else
                      [8, 36, 470, 528]
                  else
                    if code < 1112 then
                      [161, 219, 653, 681]
                    else
                      if code < 1113 then
                        [35, 37, 472, 530]
                      else
                        [159, 217, 652, 654]
                else
                  if code < 1116 then
                    if code < 1115 then
                      [6, 37, 465, 472, 530]
                    else
                      [159, 217, 224, 652, 683]
                  else
                    if code < 1117 then
                      [7, 34, 465, 472, 530]
                    else
                      if code < 1118 then
                        [159, 217, 224, 655, 682]
                      else
                        [6, 39, 437, 465, 534]
              else
                if code < 1124 then
                  if code < 1121 then
                    if code < 1120 then
                      [155, 224, 252, 650, 683]
                    else
                      [7, 34, 437, 465, 534]
                  else
                    if code < 1122 then
                      [155, 224, 252, 655, 682]
                    else
                      if code < 1123 then
                        [7, 34, 38, 436, 473]
                      else
                        [216, 253, 651, 655, 682]
                else
                  if code < 1127 then
                    if code < 1125 then
                      [3, 39, 437, 459, 534]
                    else
                      if code < 1126 then
                        [155, 230, 252, 650, 686]
                      else
                        [4, 437, 459, 534]
                  else
                    if code < 1128 then
                      [155, 230, 252, 685]
                    else
                      if code < 1129 then
                        [4, 38, 436, 473]
                      else
                        [216, 253, 651, 685]
            else
              if code < 1141 then
                if code < 1135 then
                  if code < 1132 then
                    if code < 1131 then
                      [38, 436, 463, 473]
                    else
                      [216, 226, 253, 651]
                  else
                    if code < 1133 then
                      [77, 78, 444]
                    else
                      if code < 1134 then
                        [245, 611, 612]
                      else
                        [77, 79, 444, 446]
                else
                  if code < 1138 then
                    if code < 1136 then
                      [243, 245, 610, 612]
                    else
                      if code < 1137 then
                        [76, 79, 442, 446]
                      else
                        [243, 247, 610, 613]
                  else
                    if code < 1139 then
                      [1, 76, 81, 442, 449]
                    else
                      if code < 1140 then
                        [240, 247, 608, 613, 688]
                      else
                        [1, 74, 81, 439, 449, 584]
              else
                if code < 1146 then
                  if code < 1143 then
                    if code < 1142 then
                      [105, 240, 250, 608, 615, 688]
                    else
                      [0, 75, 80, 586]
                  else
                    if code < 1144 then
                      [103, 609, 614, 689]
                    else
                      if code < 1145 then
                        [2, 74, 439, 456, 584]
                      else
                        [105, 233, 250, 615, 687]
                else
                  if code < 1149 then
                    if code < 1147 then
                      [75, 84, 458, 586]
                    else
                      if code < 1148 then
                        [103, 231, 605, 614]
                      else
                        [75, 82, 451, 458, 586]
                  else
                    if code < 1150 then
                      [103, 231, 238, 607, 614]
                    else
                      if code < 1151 then
                        [83, 451, 458, 586]
                      else
                        [103, 231, 238, 606]
          else
            if code < 1173 then
              if code < 1162 then
                if code < 1157 then
                  if code < 1154 then
                    if code < 1153 then
                      [2, 68, 456, 576]
                    else
                      [113, 233, 621, 687]
                  else
                    if code < 1155 then
                      [69, 70, 84, 458]
                    else
                      if code < 1156 then
                        [231, 605, 619, 620]
                      else
                        [69, 70, 82, 451, 458]
                else
                  if code < 1159 then
                    if code < 1158 then
                      [231, 238, 607, 619, 620]
                    else
                      [67, 69, 83, 451, 458]
                  else
                    if code < 1160 then
                      [231, 238, 606, 620, 622]
                    else
                      if code < 1161 then
                        [72, 73, 82, 437, 451]
                      else
                        [238, 252, 607, 616, 617]
              else
                if code < 1167 then
                  if code < 1164 then
                    if code < 1163 then
                      [67, 72, 83, 437, 451]
                    else
                      [238, 252, 606, 617, 622]
                  else
                    if code < 1165 then
                      [67, 71, 83, 436]
                    else
                      if code < 1166 then
                        [253, 606, 618, 622]
                      else
                        [8, 68, 470, 576]
                else
                  if code < 1170 then
                    if code < 1168 then
                      [113, 219, 621, 681]
                    else
                      if code < 1169 then
                        [69, 70, 88, 472]
                      else
                        [217, 601, 619, 620]
                  else
                    if code < 1171 then
                      [6, 69, 70, 465, 472]
                    else
                      if code < 1172 then
                        [217, 224, 619, 620, 683]
                      else
                        [7, 67, 69, 465, 472]
            else
              if code < 1184 then
                if code < 1178 then
                  if code < 1175 then
                    if code < 1174 then
                      [217, 224, 620, 622, 682]
                    else
                      [6, 72, 73, 437, 465]
                  else
                    if code < 1176 then
                      [224, 252, 616, 617, 683]
                    else
                      if code < 1177 then
                        [7, 67, 72, 437, 465]
                      else
                        [224, 252, 617, 622, 682]
                else
                  if code < 1181 then
                    if code < 1179 then
                      [7, 67, 71, 436, 473]
                    else
                      if code < 1180 then
                        [216, 253, 618, 622, 682]
                      else
                        [3, 72, 73, 437, 459]
                  else
                    if code < 1182 then
                      [230, 252, 616, 617, 686]
                    else
                      if code < 1183 then
                        [4, 72, 85, 437, 459]
                      else
                        [230, 252, 604, 617, 685]
              else
                if code < 1189 then
                  if code < 1186 then
                    if code < 1185 then
                      [4, 71, 85, 436, 473]
                    else
                      [216, 253, 604, 618, 685]
                  else
                    if code < 1187 then
                      [71, 87, 436, 463, 473]
                    else
                      if code < 1188 then
                        [216, 226, 253, 602, 618]
                      else
                        [8, 55, 470, 556]
                else
                  if code < 1192 then
                    if code < 1190 then
                      [133, 219, 634, 681]
                    else
                      if code < 1191 then
                        [54, 56, 88, 472]
                      else
                        [217, 601, 633, 635]
                  else
                    if code < 1193 then
                      [6, 52, 56, 465, 472]
                    else
                      if code < 1194 then
                        [217, 224, 633, 637, 683]
                      else
                        [7, 53, 56, 465, 472]
      else
        if code < 1280 then
          if code < 1237 then
            if code < 1216 then
              if code < 1205 then
                if code < 1200 then
                  if code < 1197 then
                    if code < 1196 then
                      [217, 224, 633, 636, 682]
                    else
                      [6, 52, 58, 465, 561]
                  else
                    if code < 1198 then
                      [128, 224, 631, 637, 683]
                    else
                      if code < 1199 then
                        [7, 53, 58, 465, 561]
                      else
                        [128, 224, 631, 636, 682]
                else
                  if code < 1202 then
                    if code < 1201 then
                      [7, 53, 57, 473, 559]
                    else
                      [130, 216, 632, 636, 682]
                  else
                    if code < 1203 then
                      [3, 50, 58, 459, 561]
                    else
                      if code < 1204 then
                        [128, 230, 631, 639, 686]
                      else
                        [4, 58, 85, 459, 561]
              else
                if code < 1210 then
                  if code < 1207 then
                    if code < 1206 then
                      [128, 230, 604, 631, 685]
                    else
                      [4, 57, 85, 473, 559]
                  else
                    if code < 1208 then
                      [130, 216, 604, 632, 685]
                    else
                      if code < 1209 then
                        [57, 87, 463, 473, 559]
                      else
                        [130, 216, 226, 602, 632]
                else
                  if code < 1213 then
                    if code < 1211 then
                      [3, 50, 63, 459, 570]
                    else
                      if code < 1212 then
                        [119, 230, 626, 639, 686]
                      else
                        [4, 64, 85, 459, 570]
                  else
                    if code < 1214 then
                      [119, 230, 604, 625, 685]
                    else
                      if code < 1215 then
                        [4, 64, 85, 568]
                      else
                        [121, 604, 625, 685]
            else
              if code < 1226 then
                if code < 1221 then
                  if code < 1218 then
                    if code < 1217 then
                      [66, 87, 463, 568]
                    else
                      [121, 226, 602, 623]
                  else
                    if code < 1219 then
                      [60, 66, 87, 463]
                    else
                      if code < 1220 then
                        [226, 602, 623, 629]
                      else
                        [5, 51, 59, 61, 62, 65, 86, 566]
                else
                  if code < 1223 then
                    if code < 1222 then
                      [123, 603, 624, 627, 628, 630, 638, 684]
                    else
                      [77, 78, 366]
                  else
                    if code < 1224 then
                      [323, 611, 612]
                    else
                      if code < 1225 then
                        [77, 79, 366, 368]
                      else
                        [321, 323, 610, 612]
              else
                if code < 1231 then
                  if code < 1228 then
                    if code < 1227 then
                      [76, 79, 364, 368]
                    else
                      [321, 325, 610, 613]
                  else
                    if code < 1229 then
                      [76, 81, 364, 369]
                    else
                      if code < 1230 then
                        [320, 325, 608, 613]
                      else
                        [74, 81, 360, 369, 584]
                else
                  if code < 1234 then
                    if code < 1232 then
                      [105, 320, 329, 608, 615]
                    else
                      if code < 1233 then
                        [75, 80, 362, 586]
                      else
                        [103, 327, 609, 614]
                  else
                    if code < 1235 then
                      [74, 360, 376, 584]
                    else
                      if code < 1236 then
                        [105, 313, 329, 615]
                      else
                        [75, 84, 362, 586]
          else
            if code < 1258 then
              if code < 1247 then
                if code < 1242 then
                  if code < 1239 then
                    if code < 1238 then
                      [103, 327, 605, 614]
                    else
                      [75, 82, 362, 371, 586]
                  else
                    if code < 1240 then
                      [103, 318, 327, 607, 614]
                    else
                      if code < 1241 then
                        [83, 362, 371, 586]
                      else
                        [103, 318, 327, 606]
                else
                  if code < 1244 then
                    if code < 1243 then
                      [68, 376, 576]
                    else
                      [113, 313, 621]
                  else
                    if code < 1245 then
                      [69, 70, 84, 355]
                    else
                      if code < 1246 then
                        [334, 605, 619, 620]
                      else
                        [69, 70, 82, 355, 371]
              else
                if code < 1252 then
                  if code < 1249 then
                    if code < 1248 then
                      [318, 334, 607, 619, 620]
                    else
                      [67, 69, 83, 355, 371]
                  else
                    if code < 1250 then
                      [318, 334, 606, 620, 622]
                    else
                      if code < 1251 then
                        [72, 73, 82, 358, 371]
                      else
                        [318, 331, 607, 616, 617]
                else
                  if code < 1255 then
                    if code < 1253 then
                      [67, 72, 83, 358, 371]
                    else
                      if code < 1254 then
                        [318, 331, 606, 617, 622]
                      else
                        [67, 71, 83, 357]
                  else
                    if code < 1256 then
                      [332, 606, 618, 622]
                    else
                      if code < 1257 then
                        [68, 390, 576]
                      else
                        [113, 299, 621]
            else
              if code < 1269 then
                if code < 1263 then
                  if code < 1260 then
                    if code < 1259 then
                      [69, 70, 88, 355]
                    else
                      [334, 601, 619, 620]
                  else
                    if code < 1261 then
                      [69, 70, 355, 385]
                    else
                      if code < 1262 then
                        [304, 334, 619, 620]
                      else
                        [67, 69, 355, 385, 387]
                else
                  if code < 1266 then
                    if code < 1264 then
                      [302, 304, 334, 620, 622]
                    else
                      if code < 1265 then
                        [72, 73, 358, 385]
                      else
                        [304, 331, 616, 617]
                  else
                    if code < 1267 then
                      [67, 72, 358, 385, 387]
                    else
                      if code < 1268 then
                        [302, 304, 331, 617, 622]
                      else
                        [67, 71, 357, 387, 393]
              else
                if code < 1274 then
                  if code < 1271 then
                    if code < 1270 then
                      [296, 302, 332, 618, 622]
                    else
                      [72, 73, 358, 380]
                  else
                    if code < 1272 then
                      [309, 331, 616, 617]
                    else
                      if code < 1273 then
                        [72, 85, 358, 380, 382]
                      else
                        [307, 309, 331, 604, 617]
                else
                  if code < 1277 then
                    if code < 1275 then
                      [71, 85, 357, 382, 393]
                    else
                      if code < 1276 then
                        [296, 307, 332, 604, 618]
                      else
                        [71, 87, 357, 384, 393]
                  else
                    if code < 1278 then
                      [296, 305, 332, 602, 618]
                    else
                      if code < 1279 then
                        [55, 390, 556]
                      else
                        [133, 299, 634]
        else
          if code < 1323 then
            if code < 1301 then
              if code < 1290 then
                if code < 1285 then
                  if code < 1282 then
                    if code < 1281 then
                      [54, 56, 88, 345]
                    else
                      [344, 601, 633, 635]
                  else
                    if code < 1283 then
                      [52, 56, 345, 385]
                    else
                      if code < 1284 then
                        [304, 344, 633, 637]
                      else
                        [53, 56, 345, 385, 387]
                else
                  if code < 1287 then
                    if code < 1286 then
                      [302, 304, 344, 633, 636]
                    else
                      [52, 58, 385, 561]
                  else
                    if code < 1288 then
                      [128, 304, 631, 637]
                    else
                      if code < 1289 then
                        [53, 58, 385, 387, 561]
                      else
                        [128, 302, 304, 631, 636]
              else
                if code < 1295 then
                  if code < 1292 then
                    if code < 1291 then
                      [53, 57, 387, 393, 559]
                    else
                      [130, 296, 302, 632, 636]
                  else
                    if code < 1293 then
                      [50, 58, 380, 561]
                    else
                      if code < 1294 then
                        [128, 309, 631, 639]
                      else
                        [58, 85, 380, 382, 561]
                else
                  if code < 1298 then
                    if code < 1296 then
                      [128, 307, 309, 604, 631]
                    else
                      if code < 1297 then
                        [57, 85, 382, 393, 559]
                      else
                        [130, 296, 307, 604, 632]
                  else
                    if code < 1299 then
                      [57, 87, 384, 393, 559]
                    else
                      if code < 1300 then
                        [130, 296, 305, 602, 632]
                      else
                        [50, 63, 380, 570]
            else
              if code < 1312 then
                if code < 1306 then
                  if code < 1303 then
                    if code < 1302 then
                      [119, 309, 626, 639]
                    else
                      [64, 85, 380, 382, 570]
                  else
                    if code < 1304 then
                      [119, 307, 309, 604, 625]
                    else
                      if code < 1305 then
                        [64, 85, 351, 382, 568]
                      else
                        [121, 307, 338, 604, 625]
                else
                  if code < 1309 then
                    if code < 1307 then
                      [66, 87, 351, 384, 568]
                    else
                      if code < 1308 then
                        [121, 305, 338, 602, 623]
                      else
                        [60, 66, 87, 348, 384]
                  else
                    if code < 1310 then
                      [305, 341, 602, 623, 629]
                    else
                      if code < 1311 then
                        [51, 59, 61, 62, 65, 86, 350, 566]
                      else
                        [123, 339, 603, 624, 627, 628, 630, 638]
              else
                if code < 1317 then
                  if code < 1314 then
                    if code < 1313 then
                      [55, 423, 556]
                    else
                      [133, 266, 634]
                  else
                    if code < 1315 then
                      [54, 56, 345, 425]
                    else
                      if code < 1316 then
                        [264, 344, 633, 635]
                      else
                        [52, 56, 345, 425]
                else
                  if code < 1320 then
                    if code < 1318 then
                      [264, 344, 633, 637]
                    else
                      if code < 1319 then
                        [53, 56, 345, 420, 425]
                      else
                        [264, 269, 344, 633, 636]
                  else
                    if code < 1321 then
                      [52, 58, 429, 561]
                    else
                      if code < 1322 then
                        [128, 260, 631, 637]
                      else
                        [53, 58, 420, 429, 561]
          else
            if code < 1344 then
              if code < 1333 then
                if code < 1328 then
                  if code < 1325 then
                    if code < 1324 then
                      [128, 260, 269, 631, 636]
                    else
                      [53, 57, 420, 427, 559]
                  else
                    if code < 1326 then
                      [130, 262, 269, 632, 636]
                    else
                      if code < 1327 then
                        [50, 58, 429, 561]
                      else
                        [128, 260, 631, 639]
                else
                  if code < 1330 then
                    if code < 1329 then
                      [58, 415, 429, 561]
                    else
                      [128, 260, 274, 631]
                  else
                    if code < 1331 then
                      [57, 415, 427, 559]
                    else
                      if code < 1332 then
                        [130, 262, 274, 632]
                      else
                        [57, 418, 427, 559]
              else
                if code < 1338 then
                  if code < 1335 then
                    if code < 1334 then
                      [130, 262, 271, 632]
                    else
                      [50, 63, 433, 570]
                  else
                    if code < 1336 then
                      [119, 256, 626, 639]
                    else
                      if code < 1337 then
                        [64, 415, 433, 570]
                      else
                        [119, 256, 274, 625]
                else
                  if code < 1341 then
                    if code < 1339 then
                      [64, 351, 415, 568]
                    else
                      if code < 1340 then
                        [121, 274, 338, 625]
                      else
                        [66, 351, 418, 568]
                  else
                    if code < 1342 then
                      [121, 271, 338, 623]
                    else
                      if code < 1343 then
                        [60, 66, 348, 418]
                      else
                        [271, 341, 623, 629]
            else
              if code < 1355 then
                if code < 1349 then
                  if code < 1346 then
                    if code < 1345 then
                      [51, 59, 61, 62, 65, 350, 431, 566]
                    else
                      [123, 258, 339, 624, 627, 628, 630, 638]
                  else
                    if code < 1347 then
                      [63, 399, 433, 570]
                    else
                      if code < 1348 then
                        [119, 256, 290, 626]
                      else
                        [64, 399, 433, 570]
                else
                  if code < 1352 then
                    if code < 1350 then
                      [119, 256, 290, 625]
                    else
                      if code < 1351 then
                        [64, 351, 397, 568]
                      else
                        [121, 292, 338, 625]
                  else
                    if code < 1353 then
                      [66, 351, 397, 568]
                    else
                      if code < 1354 then
                        [121, 292, 338, 623]
                      else
                        [60, 66, 348, 395]
              else
                if code < 1360 then
                  if code < 1357 then
                    if code < 1356 then
                      [294, 341, 623, 629]
                    else
                      [59, 61, 62, 65, 350, 396, 431, 566]
                  else
                    if code < 1358 then
                      [123, 258, 293, 339, 624, 627, 628, 630]
                    else
                      if code < 1359 then
                        [60, 348, 395, 408]
                      else
                        [281, 294, 341, 629]
                else
                  if code < 1363 then
                    if code < 1361 then
                      [59, 61, 62, 350, 396, 410, 431, 566]
                    else
                      if code < 1362 then
                        [123, 258, 279, 293, 339, 627, 628, 630]
                      else
                        [61, 62, 350, 396, 404, 410, 431, 566]
                  else
                    if code < 1364 then
                      [123, 258, 279, 285, 293, 339, 627, 628]
                    else
                      if code < 1365 then
                        [61, 350, 396, 404, 407, 410, 431, 566]
                      else
                        [123, 258, 279, 282, 285, 293, 339, 628]

def supportSlots (i : Fin 1366) : List (Fin 690) := supportTable i.val

end JSP000404Research.FifteenPhase.Sparse
