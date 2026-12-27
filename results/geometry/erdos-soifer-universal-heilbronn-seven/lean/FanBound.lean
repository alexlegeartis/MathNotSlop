import FanCert0
import FanCert1
import FanCert2
import FanCert3
import FanCert4
import FanConvex
import FanEar
import FanCenter
noncomputable section
namespace Soifer.Fan
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/- Each case name records the path of signs (P or N) in the order
s123, ..., s156 listed in Feasible. A certificate can use only a subset
of the signs. The case split itself is part of the proof. -/
/-- The 240 integer certificates and 15 special cases exhaust every sign pattern. -/
theorem impossible {x : Data F} (h : Feasible x) : False := by
  rcases h.s123 with t123 | t123
  · rcases h.s234 with t234 | t234
    · rcases h.s345 with t345 | t345
      · rcases h.s456 with t456 | t456
        · rcases h.s124 with t124 | t124
          · rcases h.s134 with t134 | t134
            · rcases h.s235 with t235 | t235
              · rcases h.s245 with t245 | t245
                · rcases h.s346 with t346 | t346
                  · rcases h.s356 with t356 | t356
                    · rcases h.s125 with t125 | t125
                      · rcases h.s135 with t135 | t135
                        · rcases h.s145 with t145 | t145
                          · rcases h.s236 with t236 | t236
                            · rcases h.s246 with t246 | t246
                              · rcases h.s256 with t256 | t256
                                · rcases h.s126 with t126 | t126
                                  · rcases h.s136 with t136 | t136
                                    · rcases h.s146 with t146 | t146
                                      · rcases h.s156 with t156 | t156
                                        · exact leaf0 h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246 t256 t126 t136 t146 t156
                                        · exact casePPPPPPPPPPPPPPPPPPPN h t256 t126 t156
                                      · exact casePPPPPPPPPPPPPPPPPPN h t124 t246 t126 t146
                                    · exact casePPPPPPPPPPPPPPPPPN h t134 t346 t236 t126 t136
                                  · exact casePPPPPPPPPPPPPPPPN h t123 t236 t126
                                · exact casePPPPPPPPPPPPPPPN h t234 t456 t246 t256
                              · exact casePPPPPPPPPPPPPPN h t456 t245 t346 t236 t246
                            · exact casePPPPPPPPPPPPPN h t235 t356 t236
                          · exact casePPPPPPPPPPPPN h t245 t125 t145
                        · exact casePPPPPPPPPPPN h t235 t125 t135
                      · exact casePPPPPPPPPPN h t124 t245 t125
                    · exact casePPPPPPPPPN h t456 t346 t356
                  · exact casePPPPPPPPN h t345 t456 t346
                · exact casePPPPPPPN h t345 t235 t245
              · exact casePPPPPPN h t234 t345 t235
            · exact casePPPPPN h t234 t124 t134
          · exact casePPPPN h t123 t234 t124
        · rcases h.s124 with t124 | t124
          · rcases h.s134 with t134 | t134
            · rcases h.s235 with t235 | t235
              · rcases h.s245 with t245 | t245
                · rcases h.s346 with t346 | t346
                  · rcases h.s356 with t356 | t356
                    · rcases h.s125 with t125 | t125
                      · rcases h.s135 with t135 | t135
                        · rcases h.s145 with t145 | t145
                          · exact casePPPNPPPPPPPPP h t123 t234 t345 t456 t124 t134 t235 t245 t356 t125 t135 t145
                          · exact casePPPNPPPPPPPPN h t456 t245 t125 t145
                        · exact casePPPNPPPPPPPN h t345 t456 t134 t235 t125 t135
                      · exact casePPPNPPPPPPN h t123 t456 t235 t125
                    · rcases h.s125 with t125 | t125
                      · rcases h.s135 with t135 | t135
                        · rcases h.s145 with t145 | t145
                          · rcases h.s236 with t236 | t236
                            · rcases h.s246 with t246 | t246
                              · rcases h.s256 with t256 | t256
                                · rcases h.s126 with t126 | t126
                                  · rcases h.s136 with t136 | t136
                                    · rcases h.s146 with t146 | t146
                                      · rcases h.s156 with t156 | t156
                                        · exact leaf1 h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246 t256 t126 t136 t146 t156
                                        · exact casePPPNPPPPPNPPPPPPPPPN h t234 t456 t245 t256 t126 t156
                                      · exact casePPPNPPPPPNPPPPPPPPN h t456 t346 t136 t146
                                    · exact casePPPNPPPPPNPPPPPPPN h t235 t356 t256 t126 t136
                                  · exact casePPPNPPPPPNPPPPPPN h t123 t356 t236 t126
                                · rcases h.s126 with t126 | t126
                                  · rcases h.s136 with t136 | t136
                                    · rcases h.s146 with t146 | t146
                                      · rcases h.s156 with t156 | t156
                                        · exact leaf2 h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246 t256 t126 t136 t146 t156
                                        · exact casePPPNPPPPPNPPPPPNPPPN h t123 t234 t345 t456 t124 t134 t346 t356 t135 t145 t236 t246 t256 t126 t136 t156
                                      · exact casePPPNPPPPPNPPPPPNPPN h t456 t246 t126 t146
                                    · exact casePPPNPPPPPNPPPPPNPN h t456 t134 t346 t236 t126 t136
                                  · exact casePPPNPPPPPNPPPPPNN h t456 t124 t246 t126
                              · exact casePPPNPPPPPNPPPPN h t456 t346 t236 t246
                            · exact casePPPNPPPPPNPPPN h t234 t456 t346 t236
                          · exact casePPPNPPPPPNPPN h t456 t245 t125 t145
                        · exact casePPPNPPPPPNPN h t345 t456 t124 t235 t245 t125 t135
                      · exact casePPPNPPPPPNN h t123 t456 t235 t125
                  · exact casePPPNPPPPN h t123 t234 t345 t456 t134 t235 t245 t346
                · exact casePPPNPPPN h t345 t456 t235 t245
              · exact casePPPNPPN h t234 t345 t456 t235
            · exact casePPPNPN h t234 t456 t124 t134
          · exact casePPPNN h t123 t234 t456 t124
      · rcases h.s456 with t456 | t456
        · rcases h.s124 with t124 | t124
          · rcases h.s134 with t134 | t134
            · rcases h.s235 with t235 | t235
              · rcases h.s245 with t245 | t245
                · rcases h.s346 with t346 | t346
                  · exact casePPNPPPPPP h t123 t234 t345 t456 t134 t245 t346
                  · rcases h.s356 with t356 | t356
                    · rcases h.s125 with t125 | t125
                      · rcases h.s135 with t135 | t135
                        · rcases h.s145 with t145 | t145
                          · rcases h.s236 with t236 | t236
                            · rcases h.s246 with t246 | t246
                              · rcases h.s256 with t256 | t256
                                · rcases h.s126 with t126 | t126
                                  · rcases h.s136 with t136 | t136
                                    · rcases h.s146 with t146 | t146
                                      · rcases h.s156 with t156 | t156
                                        · exact leaf3 h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246 t256 t126 t136 t146 t156
                                        · exact casePPNPPPPPNPPPPPPPPPPN h t345 t125 t256 t126 t156
                                      · exact casePPNPPPPPNPPPPPPPPPN h t234 t345 t145 t246 t256 t126 t146
                                    · exact casePPNPPPPPNPPPPPPPPN h t234 t346 t246 t126 t136
                                  · exact casePPNPPPPPNPPPPPPPN h t123 t345 t346 t236 t126
                                · exact casePPNPPPPPNPPPPPPN h t234 t345 t346 t356 t236 t246 t256
                              · exact casePPNPPPPPNPPPPPN h t123 t234 t345 t456 t245 t246
                            · exact casePPNPPPPPNPPPPN h t234 t345 t235 t245 t356 t236
                          · exact casePPNPPPPPNPPPN h t234 t345 t245 t125 t145
                        · exact casePPNPPPPPNPPN h t234 t345 t245 t125 t135
                      · exact casePPNPPPPPNPN h t123 t234 t345 t245 t125
                    · exact casePPNPPPPPNN h t123 t234 t345 t456 t235 t245 t356
                · rcases h.s346 with t346 | t346
                  · rcases h.s356 with t356 | t356
                    · rcases h.s125 with t125 | t125
                      · rcases h.s135 with t135 | t135
                        · rcases h.s145 with t145 | t145
                          · rcases h.s236 with t236 | t236
                            · rcases h.s246 with t246 | t246
                              · rcases h.s256 with t256 | t256
                                · rcases h.s126 with t126 | t126
                                  · rcases h.s136 with t136 | t136
                                    · rcases h.s146 with t146 | t146
                                      · rcases h.s156 with t156 | t156
                                        · exact leaf4 h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246 t256 t126 t136 t146 t156
                                        · exact casePPNPPPPNPPPPPPPPPPPN h t456 t245 t246 t126 t156
                                      · exact casePPNPPPPNPPPPPPPPPPN h t456 t245 t125 t246 t126 t146
                                    · exact casePPNPPPPNPPPPPPPPPN h t345 t134 t145 t236 t126 t136
                                  · exact casePPNPPPPNPPPPPPPPN h t456 t124 t245 t145 t246 t126
                                · exact casePPNPPPPNPPPPPPPN h t456 t245 t246 t256
                              · exact casePPNPPPPNPPPPPPN h t234 t345 t346 t236 t246
                            · exact casePPNPPPPNPPPPPN h t345 t235 t356 t236
                          · rcases h.s236 with t236 | t236
                            · rcases h.s246 with t246 | t246
                              · rcases h.s256 with t256 | t256
                                · rcases h.s126 with t126 | t126
                                  · rcases h.s136 with t136 | t136
                                    · rcases h.s146 with t146 | t146
                                      · rcases h.s156 with t156 | t156
                                        · exact leaf5 h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246 t256 t126 t136 t146 t156
                                        · exact casePPNPPPPNPPPPNPPPPPPN h t456 t145 t146 t156
                                      · exact casePPNPPPPNPPPPNPPPPPN h t456 t245 t125 t246 t126 t146
                                    · exact casePPNPPPPNPPPPNPPPPN h t123 t345 t236 t126 t136
                                  · exact casePPNPPPPNPPPPNPPPN h t245 t125 t256 t126
                                · exact casePPNPPPPNPPPPNPPN h t456 t245 t246 t256
                              · exact casePPNPPPPNPPPPNPN h t234 t345 t346 t236 t246
                            · exact casePPNPPPPNPPPPNN h t345 t235 t356 t236
                        · exact casePPNPPPPNPPPN h t345 t235 t125 t135
                      · exact casePPNPPPPNPPN h t123 t345 t235 t125
                    · exact casePPNPPPPNPN h t345 t456 t346 t356
                  · rcases h.s356 with t356 | t356
                    · rcases h.s125 with t125 | t125
                      · rcases h.s135 with t135 | t135
                        · rcases h.s145 with t145 | t145
                          · rcases h.s236 with t236 | t236
                            · rcases h.s246 with t246 | t246
                              · exact casePPNPPPPNNPPPPPP h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t145 t246
                              · rcases h.s256 with t256 | t256
                                · rcases h.s126 with t126 | t126
                                  · rcases h.s136 with t136 | t136
                                    · rcases h.s146 with t146 | t146
                                      · rcases h.s156 with t156 | t156
                                        · exact leaf6 h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246 t256 t126 t136 t146 t156
                                        · exact casePPNPPPPNNPPPPPNPPPPN h t124 t245 t246 t256 t126 t146 t156
                                      · exact casePPNPPPPNNPPPPPNPPPN h t345 t134 t356 t145 t146
                                    · exact casePPNPPPPNNPPPPPNPPN h t345 t346 t236 t126 t136
                                  · exact casePPNPPPPNNPPPPPNPN h t124 t245 t145 t246 t256 t126
                                · exact casePPNPPPPNNPPPPPNN h t345 t235 t245 t356 t236 t256
                            · exact casePPNPPPPNNPPPPN h t345 t235 t356 t236
                          · rcases h.s236 with t236 | t236
                            · rcases h.s246 with t246 | t246
                              · exact casePPNPPPPNNPPPNPP h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246
                              · rcases h.s256 with t256 | t256
                                · rcases h.s126 with t126 | t126
                                  · rcases h.s136 with t136 | t136
                                    · rcases h.s146 with t146 | t146
                                      · exact casePPNPPPPNNPPPNPNPPPP h t123 t234 t345 t456 t134 t235 t245 t346 t356 t125 t135 t145 t246 t146
                                      · rcases h.s156 with t156 | t156
                                        · exact leaf7 h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246 t256 t126 t136 t146 t156
                                        · exact casePPNPPPPNNPPPNPNPPPNN h t245 t145 t256 t126 t156
                                    · exact casePPNPPPPNNPPPNPNPPN h t346 t236 t126 t136
                                  · exact casePPNPPPPNNPPPNPNPN h t123 t346 t236 t126
                                · exact casePPNPPPPNNPPPNPNN h t345 t235 t245 t356 t236 t256
                            · exact casePPNPPPPNNPPPNN h t345 t235 t356 t236
                        · exact casePPNPPPPNNPPN h t345 t235 t125 t135
                      · exact casePPNPPPPNNPN h t123 t345 t235 t125
                    · exact casePPNPPPPNNN h t123 t234 t345 t456 t134 t235 t245 t356
              · exact casePPNPPPN h t123 t234 t345 t456 t235
            · exact casePPNPPN h t234 t345 t124 t134
          · exact casePPNPN h t123 t234 t345 t124
        · exact casePPNN h t123 t234 t345 t456
    · rcases h.s345 with t345 | t345
      · rcases h.s456 with t456 | t456
        · rcases h.s124 with t124 | t124
          · rcases h.s134 with t134 | t134
            · rcases h.s235 with t235 | t235
              · exact casePNPPPPP h t123 t234 t345 t456 t124 t134 t235
              · rcases h.s245 with t245 | t245
                · rcases h.s346 with t346 | t346
                  · rcases h.s356 with t356 | t356
                    · rcases h.s125 with t125 | t125
                      · rcases h.s135 with t135 | t135
                        · rcases h.s145 with t145 | t145
                          · rcases h.s236 with t236 | t236
                            · rcases h.s246 with t246 | t246
                              · rcases h.s256 with t256 | t256
                                · rcases h.s126 with t126 | t126
                                  · rcases h.s136 with t136 | t136
                                    · rcases h.s146 with t146 | t146
                                      · rcases h.s156 with t156 | t156
                                        · exact leaf8 h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246 t256 t126 t136 t146 t156
                                        · exact casePNPPPPNPPPPPPPPPPPPN h t356 t136 t156
                                      · exact casePNPPPPNPPPPPPPPPPPN h t234 t124 t346 t236 t246 t126 t146
                                    · exact casePNPPPPNPPPPPPPPPPN h t235 t356 t125 t236 t126 t136
                                  · exact casePNPPPPNPPPPPPPPPN h t123 t235 t125 t135 t256 t126
                                · exact casePNPPPPNPPPPPPPPN h t235 t356 t236 t256
                              · exact casePNPPPPNPPPPPPPN h t234 t346 t236 t246
                            · rcases h.s246 with t246 | t246
                              · rcases h.s256 with t256 | t256
                                · rcases h.s126 with t126 | t126
                                  · rcases h.s136 with t136 | t136
                                    · rcases h.s146 with t146 | t146
                                      · rcases h.s156 with t156 | t156
                                        · exact leaf9 h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246 t256 t126 t136 t146 t156
                                        · exact casePNPPPPNPPPPPPNPPPPPN h t456 t146 t156
                                      · exact casePNPPPPNPPPPPPNPPPPN h t234 t124 t235 t145 t256 t146
                                    · exact casePNPPPPNPPPPPPNPPPN h t234 t356 t135 t136
                                  · exact casePNPPPPNPPPPPPNPPN h t123 t234 t134 t236 t246 t126
                                · exact casePNPPPPNPPPPPPNPN h t456 t235 t245 t246 t256
                              · exact casePNPPPPNPPPPPPNN h t234 t456 t245 t246
                          · exact casePNPPPPNPPPPPN h t123 t234 t235 t245 t125 t135 t145
                        · exact casePNPPPPNPPPPN h t123 t234 t134 t245 t135
                      · exact casePNPPPPNPPPN h t123 t234 t345 t134 t235 t125
                    · exact casePNPPPPNPPN h t234 t456 t346 t356
                  · exact casePNPPPPNPN h t345 t456 t235 t245 t346
                · exact casePNPPPPNN h t123 t234 t345 t456 t134 t235 t245
            · rcases h.s235 with t235 | t235
              · rcases h.s245 with t245 | t245
                · rcases h.s346 with t346 | t346
                  · rcases h.s356 with t356 | t356
                    · rcases h.s125 with t125 | t125
                      · rcases h.s135 with t135 | t135
                        · rcases h.s145 with t145 | t145
                          · rcases h.s236 with t236 | t236
                            · rcases h.s246 with t246 | t246
                              · rcases h.s256 with t256 | t256
                                · rcases h.s126 with t126 | t126
                                  · rcases h.s136 with t136 | t136
                                    · rcases h.s146 with t146 | t146
                                      · rcases h.s156 with t156 | t156
                                        · exact leaf10 h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246 t256 t126 t136 t146 t156
                                        · exact casePNPPPNPPPPPPPPPPPPPN h t234 t125 t256 t126 t156
                                      · exact casePNPPPNPPPPPPPPPPPPN h t134 t346 t136 t146
                                    · exact casePNPPPNPPPPPPPPPPPN h t234 t124 t346 t236 t126 t136
                                  · exact casePNPPPNPPPPPPPPPPN h t234 t124 t246 t126
                                · exact casePNPPPNPPPPPPPPPN h t234 t356 t236 t256
                              · exact casePNPPPNPPPPPPPPN h t234 t346 t236 t246
                            · exact casePNPPPNPPPPPPPN h t234 t235 t356 t236
                          · exact casePNPPPNPPPPPPN h t345 t134 t135 t145
                        · exact casePNPPPNPPPPPN h t234 t235 t125 t135
                      · exact casePNPPPNPPPPN h t234 t124 t245 t125
                    · exact casePNPPPNPPPN h t234 t456 t346 t356
                  · exact casePNPPPNPPN h t234 t345 t456 t346
                · exact casePNPPPNPN h t234 t345 t235 t245
              · rcases h.s245 with t245 | t245
                · rcases h.s346 with t346 | t346
                  · rcases h.s356 with t356 | t356
                    · rcases h.s125 with t125 | t125
                      · rcases h.s135 with t135 | t135
                        · rcases h.s145 with t145 | t145
                          · rcases h.s236 with t236 | t236
                            · exact casePNPPPNNPPPPPPP h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t135 t145 t236
                            · exact casePNPPPNNPPPPPPN h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t135 t236
                          · exact casePNPPPNNPPPPPN h t345 t134 t135 t145
                        · rcases h.s145 with t145 | t145
                          · rcases h.s236 with t236 | t236
                            · rcases h.s246 with t246 | t246
                              · rcases h.s256 with t256 | t256
                                · rcases h.s126 with t126 | t126
                                  · rcases h.s136 with t136 | t136
                                    · rcases h.s146 with t146 | t146
                                      · rcases h.s156 with t156 | t156
                                        · exact leaf11 h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246 t256 t126 t136 t146 t156
                                        · exact casePNPPPNNPPPPNPPPPPPPN h t356 t135 t136 t156
                                      · exact casePNPPPNNPPPPNPPPPPPN h t134 t346 t136 t146
                                    · exact casePNPPPNNPPPPNPPPPPN h t235 t356 t125 t236 t126 t136
                                  · exact casePNPPPNNPPPPNPPPPN h t234 t124 t246 t126
                                · exact casePNPPPNNPPPPNPPPN h t235 t356 t236 t256
                              · exact casePNPPPNNPPPPNPPN h t234 t346 t236 t246
                            · rcases h.s246 with t246 | t246
                              · rcases h.s256 with t256 | t256
                                · rcases h.s126 with t126 | t126
                                  · rcases h.s136 with t136 | t136
                                    · exact casePNPPPNNPPPPNPNPPPP h t123 t234 t345 t456 t124 t134 t235 t245 t356 t135 t145 t236 t246 t256 t126 t136
                                    · rcases h.s146 with t146 | t146
                                      · rcases h.s156 with t156 | t156
                                        · exact leaf12 h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246 t256 t126 t136 t146 t156
                                        · exact casePNPPPNNPPPPNPNPPPNPN h t456 t135 t146 t156
                                      · exact casePNPPPNNPPPPNPNPPPNN h t134 t235 t245 t125 t145 t246 t256 t126 t146
                                  · exact casePNPPPNNPPPPNPNPPN h t234 t124 t246 t126
                                · exact casePNPPPNNPPPPNPNPN h t456 t235 t246 t256
                              · exact casePNPPPNNPPPPNPNN h t234 t456 t245 t246
                          · exact casePNPPPNNPPPPNN h t234 t134 t245 t125 t145
                      · exact casePNPPPNNPPPN h t234 t456 t124 t245 t125
                    · exact casePNPPPNNPPN h t234 t456 t346 t356
                  · exact casePNPPPNNPN h t234 t345 t456 t346
                · exact casePNPPPNNN h t123 t234 t345 t134 t245
          · exact casePNPPN h t123 t234 t345 t456 t124
        · rcases h.s124 with t124 | t124
          · rcases h.s134 with t134 | t134
            · rcases h.s235 with t235 | t235
              · rcases h.s245 with t245 | t245
                · rcases h.s346 with t346 | t346
                  · rcases h.s356 with t356 | t356
                    · exact casePNPNPPPPPP h t123 t234 t345 t456 t124 t134 t235 t245 t356
                    · exact casePNPNPPPPPN h t123 t234 t345 t456 t134 t235 t245 t346 t356
                  · exact casePNPNPPPPN h t234 t345 t456 t346
                · exact casePNPNPPPN h t234 t345 t235 t245
              · rcases h.s245 with t245 | t245
                · rcases h.s346 with t346 | t346
                  · rcases h.s356 with t356 | t356
                    · exact casePNPNPPNPPP h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356
                    · rcases h.s125 with t125 | t125
                      · rcases h.s135 with t135 | t135
                        · rcases h.s145 with t145 | t145
                          · rcases h.s236 with t236 | t236
                            · exact casePNPNPPNPPNPPPP h t234 t456 t235 t356 t236
                            · rcases h.s246 with t246 | t246
                              · exact casePNPNPPNPPNPPPNP h t123 t234 t235 t346 t356 t135 t236 t246
                              · exact casePNPNPPNPPNPPPNN h t234 t345 t456 t134 t235 t245 t346 t356 t145 t246
                          · exact casePNPNPPNPPNPPN h t123 t234 t235 t245 t125 t135 t145
                        · exact casePNPNPPNPPNPN h t234 t456 t124 t134 t235 t245 t356 t135
                      · exact casePNPNPPNPPNN h t123 t234 t456 t134 t235 t125
                  · exact casePNPNPPNPN h t234 t456 t346
                · exact casePNPNPPNN h t234 t345 t456 t245
            · rcases h.s235 with t235 | t235
              · rcases h.s245 with t245 | t245
                · rcases h.s346 with t346 | t346
                  · rcases h.s356 with t356 | t356
                    · exact casePNPNPNPPPP h t123 t234 t345 t456 t124 t134 t235 t356
                    · exact casePNPNPNPPPN h t123 t234 t345 t456 t124 t134 t235 t346 t356
                  · exact casePNPNPNPPN h t456 t134 t346
                · exact casePNPNPNPN h t234 t345 t235 t245
              · rcases h.s245 with t245 | t245
                · rcases h.s346 with t346 | t346
                  · rcases h.s356 with t356 | t356
                    · exact casePNPNPNNPPP h t123 t234 t345 t456 t235 t356
                    · rcases h.s125 with t125 | t125
                      · rcases h.s135 with t135 | t135
                        · exact casePNPNPNNPPNPP h t123 t234 t456 t124 t134 t235 t245 t356 t135
                        · exact casePNPNPNNPPNPN h t123 t234 t345 t456 t124 t134 t235 t245 t356 t125 t135
                      · exact casePNPNPNNPPNN h t234 t456 t124 t245 t125
                  · exact casePNPNPNNPN h t234 t456 t124 t134 t346
                · exact casePNPNPNNN h t234 t345 t456 t245
          · exact casePNPNN h t123 t234 t456 t124
      · rcases h.s456 with t456 | t456
        · rcases h.s124 with t124 | t124
          · rcases h.s134 with t134 | t134
            · exact casePNNPPP h t123 t234 t345 t456 t124 t134
            · exact casePNNPPN h t234 t345 t456 t124 t134
          · exact casePNNPN h t123 t234 t345 t456 t124
        · exact casePNNN h t234 t345 t456
  · rcases h.s234 with t234 | t234
    · rcases h.s345 with t345 | t345
      · rcases h.s456 with t456 | t456
        · rcases h.s124 with t124 | t124
          · rcases h.s134 with t134 | t134
            · rcases h.s235 with t235 | t235
              · rcases h.s245 with t245 | t245
                · rcases h.s346 with t346 | t346
                  · rcases h.s356 with t356 | t356
                    · rcases h.s125 with t125 | t125
                      · exact caseNPPPPPPPPPP h t123 t234 t345 t456 t124 t134 t235 t346 t125
                      · exact caseNPPPPPPPPPN h t123 t124 t245 t125
                    · exact caseNPPPPPPPPN h t123 t456 t346 t356
                  · exact caseNPPPPPPPN h t123 t345 t456 t346
                · exact caseNPPPPPPN h t123 t345 t235 t245
              · exact caseNPPPPPN h t123 t234 t124 t235
            · exact caseNPPPPN h t123 t234 t124 t134
          · rcases h.s134 with t134 | t134
            · rcases h.s235 with t235 | t235
              · rcases h.s245 with t245 | t245
                · rcases h.s346 with t346 | t346
                  · rcases h.s356 with t356 | t356
                    · rcases h.s125 with t125 | t125
                      · rcases h.s135 with t135 | t135
                        · rcases h.s145 with t145 | t145
                          · rcases h.s236 with t236 | t236
                            · rcases h.s246 with t246 | t246
                              · rcases h.s256 with t256 | t256
                                · rcases h.s126 with t126 | t126
                                  · rcases h.s136 with t136 | t136
                                    · rcases h.s146 with t146 | t146
                                      · rcases h.s156 with t156 | t156
                                        · exact leaf13 h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246 t256 t126 t136 t146 t156
                                        · exact caseNPPPNPPPPPPPPPPPPPPN h t456 t124 t246 t126 t146 t156
                                      · exact caseNPPPNPPPPPPPPPPPPPN h t124 t246 t126 t146
                                    · exact caseNPPPNPPPPPPPPPPPPN h t123 t236 t126 t136
                                  · exact caseNPPPNPPPPPPPPPPPN h t123 t125 t256 t126
                                · exact caseNPPPNPPPPPPPPPPN h t456 t124 t134 t246 t256
                              · exact caseNPPPNPPPPPPPPPN h t123 t345 t235 t245 t346 t356 t236 t246
                            · exact caseNPPPNPPPPPPPPN h t234 t124 t134 t346 t236
                          · exact caseNPPPNPPPPPPPN h t124 t245 t125 t145
                        · exact caseNPPPNPPPPPPN h t123 t235 t125 t135
                      · rcases h.s135 with t135 | t135
                        · rcases h.s145 with t145 | t145
                          · rcases h.s236 with t236 | t236
                            · rcases h.s246 with t246 | t246
                              · rcases h.s256 with t256 | t256
                                · rcases h.s126 with t126 | t126
                                  · rcases h.s136 with t136 | t136
                                    · rcases h.s146 with t146 | t146
                                      · rcases h.s156 with t156 | t156
                                        · exact leaf14 h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t125 t135 t145 t236 t246 t256 t126 t136 t146 t156
                                        · exact caseNPPPNPPPPPNPPPPPPPPN h t125 t256 t126 t156
                                      · exact caseNPPPNPPPPPNPPPPPPPN h t124 t246 t126 t146
                                    · exact caseNPPPNPPPPPNPPPPPPN h t123 t236 t126 t136
                                  · exact caseNPPPNPPPPPNPPPPPN h t123 t234 t345 t456 t124 t134 t235 t346 t356 t125 t135 t145 t236 t246 t256 t126
                                · exact caseNPPPNPPPPPNPPPPN h t123 t356 t236 t256
                              · exact caseNPPPNPPPPPNPPPN h t123 t456 t245 t346 t236 t246
                            · exact caseNPPPNPPPPPNPPN h t235 t356 t125 t135 t236
                          · exact caseNPPPNPPPPPNPN h t345 t124 t135 t145
                        · exact caseNPPPNPPPPPNN h t123 t345 t134 t125 t135
                    · exact caseNPPPNPPPPN h t123 t456 t346 t356
                  · exact caseNPPPNPPPN h t123 t345 t456 t346
                · exact caseNPPPNPPN h t123 t345 t235 t245
              · exact caseNPPPNPN h t123 t234 t345 t456 t124 t134 t235
            · exact caseNPPPNN h t123 t234 t345 t456 t124 t134
        · rcases h.s124 with t124 | t124
          · rcases h.s134 with t134 | t134
            · rcases h.s235 with t235 | t235
              · rcases h.s245 with t245 | t245
                · rcases h.s346 with t346 | t346
                  · exact caseNPPNPPPPP h t123 t234 t456 t124 t346
                  · exact caseNPPNPPPPN h t123 t234 t345 t456 t124 t134 t346
                · exact caseNPPNPPPN h t123 t345 t456 t235 t245
              · exact caseNPPNPPN h t123 t234 t345 t456 t124 t235
            · exact caseNPPNPN h t123 t234 t124 t134
          · rcases h.s134 with t134 | t134
            · rcases h.s235 with t235 | t235
              · rcases h.s245 with t245 | t245
                · rcases h.s346 with t346 | t346
                  · rcases h.s356 with t356 | t356
                    · exact caseNPPNNPPPPP h t123 t345 t456 t124 t134 t356
                    · rcases h.s125 with t125 | t125
                      · rcases h.s135 with t135 | t135
                        · rcases h.s145 with t145 | t145
                          · rcases h.s236 with t236 | t236
                            · rcases h.s246 with t246 | t246
                              · rcases h.s256 with t256 | t256
                                · exact caseNPPNNPPPPNPPPPPP h t123 t234 t345 t456 t124 t134 t346 t356 t125 t256
                                · exact caseNPPNNPPPPNPPPPPN h t123 t234 t456 t124 t134 t235 t245 t346 t356 t125 t145 t236 t246 t256
                              · exact caseNPPNNPPPPNPPPPN h t456 t346 t236 t246
                            · exact caseNPPNNPPPPNPPPN h t123 t456 t124 t134 t236
                          · exact caseNPPNNPPPPNPPN h t124 t245 t125 t145
                        · exact caseNPPNNPPPPNPN h t123 t235 t125 t135
                      · rcases h.s135 with t135 | t135
                        · rcases h.s145 with t145 | t145
                          · rcases h.s236 with t236 | t236
                            · rcases h.s246 with t246 | t246
                              · rcases h.s256 with t256 | t256
                                · exact caseNPPNNPPPPNNPPPPP h t123 t234 t345 t456 t134 t245 t346 t356 t125 t135 t256
                                · exact caseNPPNNPPPPNNPPPPN h t123 t234 t345 t456 t124 t134 t346 t356 t125 t145 t236 t256
                              · exact caseNPPNNPPPPNNPPPN h t456 t346 t236 t246
                            · exact caseNPPNNPPPPNNPPN h t123 t234 t456 t124 t134 t346 t236
                          · exact caseNPPNNPPPPNNPN h t345 t456 t124 t135 t145
                        · exact caseNPPNNPPPPNNN h t123 t345 t456 t134 t346 t356 t135
                  · exact caseNPPNNPPPN h t123 t345 t456 t346
                · exact caseNPPNNPPN h t123 t345 t456 t235 t245
              · exact caseNPPNNPN h t123 t345 t456 t124 t134 t235
            · exact caseNPPNNN h t123 t234 t345 t456 t134
      · rcases h.s456 with t456 | t456
        · rcases h.s124 with t124 | t124
          · rcases h.s134 with t134 | t134
            · rcases h.s235 with t235 | t235
              · rcases h.s245 with t245 | t245
                · exact caseNPNPPPPP h t123 t234 t345 t456 t124 t134 t245
                · exact caseNPNPPPPN h t123 t234 t345 t456 t124 t245
              · exact caseNPNPPPN h t123 t234 t345 t235
            · exact caseNPNPPN h t123 t234 t124 t134
          · rcases h.s134 with t134 | t134
            · rcases h.s235 with t235 | t235
              · rcases h.s245 with t245 | t245
                · exact caseNPNPNPPP h t123 t234 t345 t124 t245
                · rcases h.s346 with t346 | t346
                  · rcases h.s356 with t356 | t356
                    · rcases h.s125 with t125 | t125
                      · exact caseNPNPNPPNPPP h t123 t345 t124 t245 t125
                      · rcases h.s135 with t135 | t135
                        · exact caseNPNPNPPNPPNP h t345 t456 t124 t134 t245 t125 t135
                        · exact caseNPNPNPPNPPNN h t123 t234 t345 t124 t235 t245 t346 t135
                    · exact caseNPNPNPPNPN h t345 t456 t346 t356
                  · rcases h.s356 with t356 | t356
                    · rcases h.s125 with t125 | t125
                      · exact caseNPNPNPPNNPP h t123 t345 t124 t245 t125
                      · rcases h.s135 with t135 | t135
                        · exact caseNPNPNPPNNPNP h t456 t124 t245 t125 t135
                        · exact caseNPNPNPPNNPNN h t123 t234 t345 t456 t124 t134 t235 t245 t346 t356 t135
                    · exact caseNPNPNPPNNN h t123 t234 t345 t456 t356
              · exact caseNPNPNPN h t123 t345 t124 t134 t235
            · exact caseNPNPNN h t123 t234 t345 t134
        · exact caseNPNN h t123 t345 t456
    · rcases h.s345 with t345 | t345
      · rcases h.s456 with t456 | t456
        · exact caseNNPP h t123 t234 t345 t456
        · exact caseNNPN h t123 t234 t456
      · exact caseNNN h t123 t234 t345

end Soifer.Fan
