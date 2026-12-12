import NativeJointStructuralCompositionMore
import NativeJointSpecificationLiteral
import NativeJointSentence

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)
abbrev RuleCode := NativeJointSpecificationLiteral.RuleCode
abbrev P := NativeJointExtensible.Proof RuleCode
abbrev inferRule := NativeJointRuleUnion.infer NativeJointCombinedCore.inferRule NativeJointFiniteInference.inferRule

def cData2 : Ty :=
  .boolean

def cData4 : Ty :=
  .scalar

def cData5 : Ty :=
  (.prod cData4 cData4)

def cData6 : Ty :=
  (.arrow cData5 cData4)

def cData7 : Ty :=
  (.arrow cData5 cData6)

def cData8 : Ty :=
  .index

def cData9 : Ty :=
  (.arrow cData8 cData6)

def cData10 : Ty :=
  (.prod cData5 cData9)

def cData11 : Ty :=
  (.prod cData4 cData10)

def cData12 : Ty :=
  (.prod cData7 cData11)

def cData15 : Ty :=
  (.prod cData4 cData5)

def cData16 : Ty :=
  (.list cData15)

def cData9076 : List Ty :=
  [cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData9078 : TypedTerm cData9076 cData4 :=
  .one

def cData9079 : TypedTerm cData9076 cData5 :=
  (.bound (.succ .zero))

def cData9080 : TypedTerm cData9076 cData4 :=
  (.fst cData9079)

def cData9081 : TypedTerm cData9076 cData4 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData9082 : TypedTerm cData9076 cData5 :=
  (.bound .zero)

def cData9083 : TypedTerm cData9076 cData4 :=
  (.fst cData9082)

def cData9084 : TypedTerm cData9076 cData4 :=
  (.mul cData9081 cData9083)

def cData9085 : TypedTerm cData9076 cData4 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData9086 : TypedTerm cData9076 cData4 :=
  (.snd cData9082)

def cData9087 : TypedTerm cData9076 cData4 :=
  (.mul cData9085 cData9086)

def cData9088 : TypedTerm cData9076 cData4 :=
  (.add cData9084 cData9087)

def cData9089 : TypedTerm cData9076 cData4 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData9090 : TypedTerm cData9076 cData4 :=
  (.mul cData9089 cData9083)

def cData9091 : TypedTerm cData9076 cData4 :=
  (.bound (.succ (.succ .zero)))

def cData9092 : TypedTerm cData9076 cData4 :=
  (.mul cData9091 cData9086)

def cData9093 : TypedTerm cData9076 cData4 :=
  (.add cData9090 cData9092)

def cData9094 : TypedTerm cData9076 cData5 :=
  (.pair cData9088 cData9093)

def cData9095 : TypedTerm cData9076 cData4 :=
  (.fst cData9094)

def cData9096 : TypedTerm cData9076 cData4 :=
  (.star cData9095)

def cData9097 : TypedTerm cData9076 cData4 :=
  (.mul cData9080 cData9096)

def cData9098 : TypedTerm cData9076 cData4 :=
  (.snd cData9079)

def cData9099 : TypedTerm cData9076 cData4 :=
  (.snd cData9094)

def cData9100 : TypedTerm cData9076 cData4 :=
  (.star cData9099)

def cData9101 : TypedTerm cData9076 cData4 :=
  (.mul cData9098 cData9100)

def cData9102 : TypedTerm cData9076 cData4 :=
  (.add cData9097 cData9101)

def cData9103 : TypedTerm cData9076 cData4 :=
  (.add cData9078 cData9102)

def cData9104 : TypedTerm cData9076 cData4 :=
  (.mul cData9103 cData9103)

def cData9105 : TypedTerm cData9076 cData4 :=
  (.mul cData9104 cData9103)

def cData9106 : TypedTerm cData9076 cData4 :=
  (.neg cData9102)

def cData9107 : TypedTerm cData9076 cData4 :=
  (.add cData9078 cData9106)

def cData9108 : TypedTerm cData9076 cData4 :=
  (.mul cData9107 cData9107)

def cData9109 : TypedTerm cData9076 cData4 :=
  (.mul cData9108 cData9107)

def cData9110 : TypedTerm cData9076 cData4 :=
  (.inv cData9109)

def cData9112 : TypedTerm cData9076 cData4 :=
  (.star cData9081)

def cData9113 : TypedTerm cData9076 cData4 :=
  (.mul cData9112 cData9080)

def cData9114 : TypedTerm cData9076 cData4 :=
  (.star cData9089)

def cData9115 : TypedTerm cData9076 cData4 :=
  (.mul cData9114 cData9098)

def cData9116 : TypedTerm cData9076 cData4 :=
  (.add cData9113 cData9115)

def cData9117 : TypedTerm cData9076 cData4 :=
  (.star cData9085)

def cData9118 : TypedTerm cData9076 cData4 :=
  (.mul cData9117 cData9080)

def cData9119 : TypedTerm cData9076 cData4 :=
  (.star cData9091)

def cData9120 : TypedTerm cData9076 cData4 :=
  (.mul cData9119 cData9098)

def cData9121 : TypedTerm cData9076 cData4 :=
  (.add cData9118 cData9120)

def cData9122 : TypedTerm cData9076 cData5 :=
  (.pair cData9116 cData9121)

def cData9123 : TypedTerm cData9076 cData4 :=
  (.fst cData9122)

def cData9124 : TypedTerm cData9076 cData4 :=
  (.star cData9083)

def cData9125 : TypedTerm cData9076 cData4 :=
  (.mul cData9123 cData9124)

def cData9126 : TypedTerm cData9076 cData4 :=
  (.snd cData9122)

def cData9127 : TypedTerm cData9076 cData4 :=
  (.star cData9086)

def cData9128 : TypedTerm cData9076 cData4 :=
  (.mul cData9126 cData9127)

def cData9129 : TypedTerm cData9076 cData4 :=
  (.add cData9125 cData9128)

def cData9130 : TypedTerm cData9076 cData4 :=
  (.add cData9078 cData9129)

def cData9131 : TypedTerm cData9076 cData4 :=
  (.mul cData9130 cData9130)

def cData9132 : TypedTerm cData9076 cData4 :=
  (.mul cData9131 cData9130)

def cData9133 : TypedTerm cData9076 cData4 :=
  (.neg cData9129)

def cData9134 : TypedTerm cData9076 cData4 :=
  (.add cData9078 cData9133)

def cData9135 : TypedTerm cData9076 cData4 :=
  (.mul cData9134 cData9134)

def cData9136 : TypedTerm cData9076 cData4 :=
  (.mul cData9135 cData9134)

def cData9137 : TypedTerm cData9076 cData4 :=
  (.inv cData9136)

def cData9234 : TypedTerm cData9076 cData2 :=
  (.boolean true)

def cData9235 : TypedTerm cData9076 cData4 :=
  (.ite cData9234 cData9105 cData9110)

def cData9236 : TypedTerm cData9076 cData4 :=
  (.ite cData9234 cData9132 cData9137)

def cData9237 : TypedFormula cData9076 :=
  (.eq cData9235 cData9236)

def cData10117 : List Ty :=
  [cData5, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10122 : TypedTerm cData10117 cData5 :=
  (.bound .zero)

def cData10123 : TypedTerm cData10117 cData4 :=
  (.fst cData10122)

def cData10127 : TypedTerm cData10117 cData4 :=
  (.snd cData10122)

def cData10206 : TypedTerm cData9076 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData10207 : TypedTerm cData9076 cData11 :=
  (.snd cData10206)

def cData10208 : TypedTerm cData9076 cData10 :=
  (.snd cData10207)

def cData10209 : TypedTerm cData9076 cData5 :=
  (.fst cData10208)

def cData10210 : TypedTerm cData9076 cData4 :=
  (.fst cData10209)

def cData10211 : TypedTerm cData9076 cData4 :=
  (.star cData10210)

def cData10213 : TypedTerm cData9076 cData4 :=
  (.snd cData10209)

def cData10214 : TypedTerm cData9076 cData4 :=
  (.star cData10213)

def cData10217 : TypedTerm cData9076 cData4 :=
  .zero

def cData10223 : TypedTerm cData9076 cData4 :=
  (.fst cData10207)

def cData10226 : TypedTerm cData9076 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData10261 : TypedTerm cData9076 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))

def cData10262 : TypedTerm cData9076 cData11 :=
  (.snd cData10261)

def cData10263 : TypedTerm cData9076 cData10 :=
  (.snd cData10262)

def cData10264 : TypedTerm cData9076 cData9 :=
  (.snd cData10263)

def cData10265 : TypedTerm cData9076 cData8 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData10266 : TypedTerm cData9076 cData6 :=
  (.app cData10264 cData10265)

def cData10267 : TypedTerm cData10117 cData16 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))

def cData10268 : List Ty :=
  [cData15, cData5, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10269 : TypedTerm cData10268 cData15 :=
  (.bound .zero)

def cData10270 : TypedTerm cData10268 cData4 :=
  (.fst cData10269)

def cData10271 : TypedTerm cData10268 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData10272 : TypedTerm cData10268 cData4 :=
  .one

def cData10273 : TypedTerm cData10268 cData5 :=
  (.bound (.succ .zero))

def cData10274 : TypedTerm cData10268 cData4 :=
  (.fst cData10273)

def cData10275 : TypedTerm cData10268 cData5 :=
  (.snd cData10269)

def cData10276 : TypedTerm cData10268 cData4 :=
  (.fst cData10275)

def cData10277 : TypedTerm cData10268 cData4 :=
  (.star cData10276)

def cData10278 : TypedTerm cData10268 cData4 :=
  (.mul cData10274 cData10277)

def cData10279 : TypedTerm cData10268 cData4 :=
  (.snd cData10273)

def cData10280 : TypedTerm cData10268 cData4 :=
  (.snd cData10275)

def cData10281 : TypedTerm cData10268 cData4 :=
  (.star cData10280)

def cData10282 : TypedTerm cData10268 cData4 :=
  (.mul cData10279 cData10281)

def cData10283 : TypedTerm cData10268 cData4 :=
  (.add cData10278 cData10282)

def cData10284 : TypedTerm cData10268 cData4 :=
  (.add cData10272 cData10283)

def cData10285 : TypedTerm cData10268 cData4 :=
  (.mul cData10284 cData10284)

def cData10286 : TypedTerm cData10268 cData4 :=
  (.mul cData10285 cData10284)

def cData10287 : TypedTerm cData10268 cData4 :=
  (.neg cData10283)

def cData10288 : TypedTerm cData10268 cData4 :=
  (.add cData10272 cData10287)

def cData10289 : TypedTerm cData10268 cData4 :=
  (.mul cData10288 cData10288)

def cData10290 : TypedTerm cData10268 cData4 :=
  (.mul cData10289 cData10288)

def cData10291 : TypedTerm cData10268 cData4 :=
  (.inv cData10290)

def cData10292 : TypedTerm cData10268 cData4 :=
  (.ite cData10271 cData10286 cData10291)

def cData10293 : TypedTerm cData10268 cData4 :=
  (.mul cData10270 cData10292)

def cData10294 : TypedTerm cData10117 cData4 :=
  (.sum cData10267 cData10293)

def cData10295 : TypedTerm cData9076 cData6 :=
  (.lam cData10294)

def cData10296 : TypedFormula cData9076 :=
  (.eq cData10266 cData10295)

def cData10297 : TypedTerm cData9076 cData5 :=
  (.fst cData10263)

def cData10298 : TypedTerm cData9076 cData4 :=
  (.fst cData10297)

def cData10299 : TypedTerm cData9076 cData4 :=
  (.star cData10298)

def cData10300 : TypedTerm cData9076 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))

def cData10301 : TypedTerm cData9076 cData4 :=
  (.fst cData10300)

def cData10302 : TypedTerm cData9076 cData4 :=
  (.mul cData10299 cData10301)

def cData10303 : TypedTerm cData9076 cData4 :=
  (.snd cData10297)

def cData10304 : TypedTerm cData9076 cData4 :=
  (.star cData10303)

def cData10305 : TypedTerm cData9076 cData4 :=
  (.snd cData10300)

def cData10306 : TypedTerm cData9076 cData4 :=
  (.mul cData10304 cData10305)

def cData10307 : TypedTerm cData9076 cData4 :=
  (.add cData10302 cData10306)

def cData10308 : TypedFormula cData9076 :=
  (.eq cData10307 cData10217)

def cData10309 : TypedTerm cData9076 cData4 :=
  (.mul cData10298 cData10305)

def cData10310 : TypedTerm cData9076 cData4 :=
  (.mul cData10303 cData10301)

def cData10311 : TypedTerm cData9076 cData4 :=
  (.neg cData10310)

def cData10312 : TypedTerm cData9076 cData4 :=
  (.add cData10309 cData10311)

def cData10313 : TypedTerm cData9076 cData4 :=
  (.fst cData10262)

def cData10314 : TypedFormula cData9076 :=
  (.eq cData10312 cData10313)

def cData10315 : TypedFormula cData9076 :=
  (.conj cData10308 cData10314)

def cData10316 : TypedTerm cData9076 cData7 :=
  (.fst cData10261)

def cData10317 : List Ty :=
  [cData5, cData5, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10318 : TypedTerm cData10317 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData10319 : TypedTerm cData10317 cData4 :=
  .one

def cData10320 : TypedTerm cData10317 cData5 :=
  (.bound (.succ .zero))

def cData10321 : TypedTerm cData10317 cData4 :=
  (.fst cData10320)

def cData10322 : TypedTerm cData10317 cData5 :=
  (.bound .zero)

def cData10323 : TypedTerm cData10317 cData4 :=
  (.fst cData10322)

def cData10324 : TypedTerm cData10317 cData4 :=
  (.star cData10323)

def cData10325 : TypedTerm cData10317 cData4 :=
  (.mul cData10321 cData10324)

def cData10326 : TypedTerm cData10317 cData4 :=
  (.snd cData10320)

def cData10327 : TypedTerm cData10317 cData4 :=
  (.snd cData10322)

def cData10328 : TypedTerm cData10317 cData4 :=
  (.star cData10327)

def cData10329 : TypedTerm cData10317 cData4 :=
  (.mul cData10326 cData10328)

def cData10330 : TypedTerm cData10317 cData4 :=
  (.add cData10325 cData10329)

def cData10331 : TypedTerm cData10317 cData4 :=
  (.add cData10319 cData10330)

def cData10332 : TypedTerm cData10317 cData4 :=
  (.mul cData10331 cData10331)

def cData10333 : TypedTerm cData10317 cData4 :=
  (.mul cData10332 cData10331)

def cData10334 : TypedTerm cData10317 cData4 :=
  (.neg cData10330)

def cData10335 : TypedTerm cData10317 cData4 :=
  (.add cData10319 cData10334)

def cData10336 : TypedTerm cData10317 cData4 :=
  (.mul cData10335 cData10335)

def cData10337 : TypedTerm cData10317 cData4 :=
  (.mul cData10336 cData10335)

def cData10338 : TypedTerm cData10317 cData4 :=
  (.inv cData10337)

def cData10339 : TypedTerm cData10317 cData4 :=
  (.ite cData10318 cData10333 cData10338)

def cData10340 : TypedTerm cData10117 cData6 :=
  (.lam cData10339)

def cData10341 : TypedTerm cData9076 cData7 :=
  (.lam cData10340)

def cData10342 : TypedFormula cData9076 :=
  (.eq cData10316 cData10341)

def cData10343 : TypedTerm cData9076 cData4 :=
  (.star cData10313)

def cData10344 : TypedTerm cData9076 cData4 :=
  (.mul cData10343 cData10313)

def cData10345 : TypedFormula cData9076 :=
  (.eq cData10344 cData9078)

def cData10346 : TypedTerm cData9076 cData4 :=
  (.mul cData10299 cData10298)

def cData10347 : TypedTerm cData9076 cData4 :=
  (.mul cData10304 cData10303)

def cData10348 : TypedTerm cData9076 cData4 :=
  (.add cData10346 cData10347)

def cData10349 : TypedFormula cData9076 :=
  (.eq cData10348 cData9078)

def cData10350 : TypedFormula cData9076 :=
  (.conj cData10345 cData10349)

def cData10351 : TypedFormula cData9076 :=
  (.conj cData10342 cData10350)

def cData10352 : List Ty :=
  [cData8, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10353 : List Ty :=
  [cData16, cData8, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10354 : TypedTerm cData10353 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))

def cData10355 : TypedTerm cData10353 cData11 :=
  (.snd cData10354)

def cData10356 : TypedTerm cData10353 cData10 :=
  (.snd cData10355)

def cData10357 : TypedTerm cData10353 cData9 :=
  (.snd cData10356)

def cData10358 : TypedTerm cData10353 cData8 :=
  (.bound (.succ .zero))

def cData10359 : TypedTerm cData10353 cData6 :=
  (.app cData10357 cData10358)

def cData10360 : List Ty :=
  [cData5, cData16, cData8, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10361 : TypedTerm cData10360 cData16 :=
  (.bound (.succ .zero))

def cData10362 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData5, cData4, cData4, cData4, cData4, cData15, cData16, cData5, cData4, cData4, cData4, cData4, cData2, cData5, cData16, cData8, cData5, cData12, cData2, cData5, cData12, cData2]

def cData10363 : TypedTerm cData10362 cData15 :=
  (.bound .zero)

def cData10364 : TypedTerm cData10362 cData4 :=
  (.fst cData10363)

def cData10365 : TypedTerm cData10362 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))

def cData10366 : TypedTerm cData10362 cData4 :=
  .one

def cData10367 : TypedTerm cData10362 cData5 :=
  (.bound (.succ .zero))

def cData10368 : TypedTerm cData10362 cData4 :=
  (.fst cData10367)

def cData10369 : TypedTerm cData10362 cData5 :=
  (.snd cData10363)

def cData10370 : TypedTerm cData10362 cData4 :=
  (.fst cData10369)

def cData10371 : TypedTerm cData10362 cData4 :=
  (.star cData10370)

def cData10372 : TypedTerm cData10362 cData4 :=
  (.mul cData10368 cData10371)

def cData10373 : TypedTerm cData10362 cData4 :=
  (.snd cData10367)

def cData10374 : TypedTerm cData10362 cData4 :=
  (.snd cData10369)

def cData10375 : TypedTerm cData10362 cData4 :=
  (.star cData10374)

def cData10376 : TypedTerm cData10362 cData4 :=
  (.mul cData10373 cData10375)

def cData10377 : TypedTerm cData10362 cData4 :=
  (.add cData10372 cData10376)

def cData10378 : TypedTerm cData10362 cData4 :=
  (.add cData10366 cData10377)

def cData10379 : TypedTerm cData10362 cData4 :=
  (.mul cData10378 cData10378)

def cData10380 : TypedTerm cData10362 cData4 :=
  (.mul cData10379 cData10378)

def cData10381 : TypedTerm cData10362 cData4 :=
  (.neg cData10377)

def cData10382 : TypedTerm cData10362 cData4 :=
  (.add cData10366 cData10381)

def cData10383 : TypedTerm cData10362 cData4 :=
  (.mul cData10382 cData10382)

def cData10384 : TypedTerm cData10362 cData4 :=
  (.mul cData10383 cData10382)

def cData10385 : TypedTerm cData10362 cData4 :=
  (.inv cData10384)

def cData10386 : TypedTerm cData10362 cData4 :=
  (.ite cData10365 cData10380 cData10385)

def cData10387 : TypedTerm cData10362 cData4 :=
  (.mul cData10364 cData10386)

def cData10388 : TypedTerm cData10360 cData4 :=
  (.sum cData10361 cData10387)

def cData10389 : TypedTerm cData10353 cData6 :=
  (.lam cData10388)

def cData10390 : TypedFormula cData10353 :=
  (.eq cData10359 cData10389)

def cData10391 : TypedFormula cData10352 :=
  (.ex cData16 cData10390)

def cData10392 : TypedFormula cData9076 :=
  (.all cData8 cData10391)

def cData10393 : TypedTerm cData9076 cData4 :=
  (.fst cData10226)

def cData10394 : TypedTerm cData9076 cData4 :=
  (.mul cData10211 cData10393)

def cData10395 : TypedTerm cData9076 cData4 :=
  (.snd cData10226)

def cData10396 : TypedTerm cData9076 cData4 :=
  (.mul cData10214 cData10395)

def cData10397 : TypedTerm cData9076 cData4 :=
  (.add cData10394 cData10396)

def cData10398 : TypedFormula cData9076 :=
  (.eq cData10397 cData10217)

def cData10399 : TypedTerm cData9076 cData4 :=
  (.mul cData10210 cData10395)

def cData10400 : TypedTerm cData9076 cData4 :=
  (.mul cData10213 cData10393)

def cData10401 : TypedTerm cData9076 cData4 :=
  (.neg cData10400)

def cData10402 : TypedTerm cData9076 cData4 :=
  (.add cData10399 cData10401)

def cData10403 : TypedFormula cData9076 :=
  (.eq cData10402 cData10223)

def cData10404 : TypedFormula cData9076 :=
  (.conj cData10398 cData10403)

def cData10405 : TypedTerm cData10117 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))

def cData10406 : TypedTerm cData10117 cData11 :=
  (.snd cData10405)

def cData10407 : TypedTerm cData10117 cData10 :=
  (.snd cData10406)

def cData10408 : TypedTerm cData10117 cData5 :=
  (.fst cData10407)

def cData10409 : TypedTerm cData10117 cData4 :=
  (.fst cData10408)

def cData10410 : TypedTerm cData10117 cData4 :=
  (.star cData10409)

def cData10411 : TypedTerm cData10117 cData4 :=
  (.mul cData10410 cData10123)

def cData10412 : TypedTerm cData10117 cData4 :=
  (.snd cData10408)

def cData10413 : TypedTerm cData10117 cData4 :=
  (.star cData10412)

def cData10414 : TypedTerm cData10117 cData4 :=
  (.mul cData10413 cData10127)

def cData10415 : TypedTerm cData10117 cData4 :=
  (.add cData10411 cData10414)

def cData10416 : TypedTerm cData10117 cData4 :=
  .zero

def cData10417 : TypedFormula cData10117 :=
  (.eq cData10415 cData10416)

def cData10418 : TypedTerm cData10117 cData4 :=
  (.mul cData10409 cData10127)

def cData10419 : TypedTerm cData10117 cData4 :=
  (.mul cData10412 cData10123)

def cData10420 : TypedTerm cData10117 cData4 :=
  (.neg cData10419)

def cData10421 : TypedTerm cData10117 cData4 :=
  (.add cData10418 cData10420)

def cData10422 : TypedTerm cData10117 cData4 :=
  (.fst cData10406)

def cData10423 : TypedFormula cData10117 :=
  (.eq cData10421 cData10422)

def cData10424 : TypedFormula cData10117 :=
  (.conj cData10417 cData10423)

def cData10425 : TypedTerm cData10117 cData5 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))

def cData10426 : TypedFormula cData10117 :=
  (.eq cData10122 cData10425)

def cData10427 : TypedFormula cData10117 :=
  (.imp cData10424 cData10426)

def cData10428 : TypedFormula cData9076 :=
  (.all cData5 cData10427)

def cData10429 : TypedFormula cData9076 :=
  (.conj cData10404 cData10428)

def cData10430 : TypedTerm cData10353 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))))))))))

def cData10431 : TypedTerm cData10353 cData11 :=
  (.snd cData10430)

def cData10432 : TypedTerm cData10353 cData10 :=
  (.snd cData10431)

def cData10433 : TypedTerm cData10353 cData9 :=
  (.snd cData10432)

def cData10434 : TypedTerm cData10353 cData6 :=
  (.app cData10433 cData10358)

def cData10435 : TypedTerm cData10362 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))))))

def cData10436 : TypedTerm cData10362 cData4 :=
  (.ite cData10435 cData10380 cData10385)

def cData10437 : TypedTerm cData10362 cData4 :=
  (.mul cData10364 cData10436)

def cData10438 : TypedTerm cData10360 cData4 :=
  (.sum cData10361 cData10437)

def cData10439 : TypedTerm cData10353 cData6 :=
  (.lam cData10438)

def cData10440 : TypedFormula cData10353 :=
  (.eq cData10434 cData10439)

def cData10441 : TypedFormula cData10352 :=
  (.ex cData16 cData10440)

def cData10442 : TypedFormula cData9076 :=
  (.all cData8 cData10441)

def cData10443 : TypedTerm cData9076 cData7 :=
  (.fst cData10206)

def cData10444 : TypedTerm cData10317 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))))

def cData10445 : TypedTerm cData10317 cData4 :=
  (.ite cData10444 cData10333 cData10338)

def cData10446 : TypedTerm cData10117 cData6 :=
  (.lam cData10445)

def cData10447 : TypedTerm cData9076 cData7 :=
  (.lam cData10446)

def cData10448 : TypedFormula cData9076 :=
  (.eq cData10443 cData10447)

def cData10449 : TypedTerm cData9076 cData4 :=
  (.star cData10223)

def cData10450 : TypedTerm cData9076 cData4 :=
  (.mul cData10449 cData10223)

def cData10451 : TypedFormula cData9076 :=
  (.eq cData10450 cData9078)

def cData10452 : TypedTerm cData9076 cData4 :=
  (.mul cData10211 cData10210)

def cData10453 : TypedTerm cData9076 cData4 :=
  (.mul cData10214 cData10213)

def cData10454 : TypedTerm cData9076 cData4 :=
  (.add cData10452 cData10453)

def cData10455 : TypedFormula cData9076 :=
  (.eq cData10454 cData9078)

def cData10456 : TypedFormula cData9076 :=
  (.conj cData10451 cData10455)

def cData10457 : TypedFormula cData9076 :=
  (.conj cData10448 cData10456)

def cData10458 : TypedFormula cData9076 :=
  (.conj cData10442 cData10457)

def cData10459 : List (TypedFormula cData9076) :=
  [cData10296, cData10315, cData10351, cData10392, cData10429, cData10458]

def cData10460 : TypedTerm cData9076 cData4 :=
  (.star cData9088)

def cData10461 : TypedTerm cData9076 cData4 :=
  (.mul cData9080 cData10460)

def cData10462 : TypedTerm cData9076 cData4 :=
  (.star cData9093)

def cData10463 : TypedTerm cData9076 cData4 :=
  (.mul cData9098 cData10462)

def cData10464 : TypedTerm cData9076 cData4 :=
  (.add cData10461 cData10463)

def cData10465 : TypedTerm cData9076 cData4 :=
  (.add cData9078 cData10464)

def cData10466 : TypedTerm cData9076 cData4 :=
  (.mul cData10465 cData10465)

def cData10467 : TypedTerm cData9076 cData4 :=
  (.mul cData10466 cData10465)

def cData10468 : TypedTerm cData9076 cData4 :=
  (.mul cData9116 cData9124)

def cData10469 : TypedTerm cData9076 cData4 :=
  (.mul cData9121 cData9127)

def cData10470 : TypedTerm cData9076 cData4 :=
  (.add cData10468 cData10469)

def cData10471 : TypedTerm cData9076 cData4 :=
  (.add cData9078 cData10470)

def cData10472 : TypedTerm cData9076 cData4 :=
  (.mul cData10471 cData10471)

def cData10473 : TypedTerm cData9076 cData4 :=
  (.mul cData10472 cData10471)

def cData10474 : TypedFormula cData9076 :=
  (.eq cData10467 cData10473)

def cData10475 : TypedFormula cData9076 :=
  (.imp cData10474 cData9237)

def cProof59 : P :=
  (.rule (.inl (.inr (.inl (.restoreFormula 2 32 (.eq (.ite (.boolean true) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))))) (.add .one (.neg (.add (.mul (.fst (.bound 1)) (.star (.fst (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.mul (.snd (.bound 1)) (.star (.snd (.pair (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))) (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))))))))) (.ite (.boolean true) (.mul (.mul (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.inv (.mul (.mul (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0)))))))) (.add .one (.neg (.add (.mul (.fst (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.fst (.bound 0)))) (.mul (.snd (.pair (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))))) (.star (.snd (.bound 0))))))))))))))))

theorem cAccepted59 : checkTyped inferRule cData9076 cData10459 cData10475 cProof59 = true :=
  by decide +kernel

def cProof60 : P :=
  (.rule (.inl (.inl (Concise.NativeJointScalarReflectionCore.RuleCode.mk [(.bound 5), (.bound 4), (.bound 3), (.bound 2), (.fst (.bound 1)), (.snd (.bound 1)), (.fst (.bound 0)), (.snd (.bound 0))] [] [] (.mul (.mul (.add (.refl .one) (.ideal (.add (.mul (.var 4) (.conj (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))) (.mul (.var 5) (.conj (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5))) (.conj (.var 6))) (.mul (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5))) (.conj (.var 7)))) [])) (.add (.refl .one) (.ideal (.add (.mul (.var 4) (.conj (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))) (.mul (.var 5) (.conj (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5))) (.conj (.var 6))) (.mul (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5))) (.conj (.var 7)))) []))) (.add (.refl .one) (.ideal (.add (.mul (.var 4) (.conj (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))))) (.mul (.var 5) (.conj (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.conj (.var 0)) (.var 4)) (.mul (.conj (.var 2)) (.var 5))) (.conj (.var 6))) (.mul (.add (.mul (.conj (.var 1)) (.var 4)) (.mul (.conj (.var 3)) (.var 5))) (.conj (.var 7)))) []))) (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))) (.mul (.mul (.add .one (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0)))))))))))

theorem cAccepted60 : checkTyped inferRule cData9076 cData10459 cData10474 cProof60 = true :=
  by decide +kernel

def cData10476 : Formula :=
  (.eq (.mul (.mul (.add .one (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0)))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))) (.add .one (.add (.mul (.fst (.bound 1)) (.star (.add (.mul (.bound 5) (.fst (.bound 0))) (.mul (.bound 4) (.snd (.bound 0)))))) (.mul (.snd (.bound 1)) (.star (.add (.mul (.bound 3) (.fst (.bound 0))) (.mul (.bound 2) (.snd (.bound 0))))))))) (.mul (.mul (.add .one (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0)))))) (.add .one (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0))))))) (.add .one (.add (.mul (.add (.mul (.star (.bound 5)) (.fst (.bound 1))) (.mul (.star (.bound 3)) (.snd (.bound 1)))) (.star (.fst (.bound 0)))) (.mul (.add (.mul (.star (.bound 4)) (.fst (.bound 1))) (.mul (.star (.bound 2)) (.snd (.bound 1)))) (.star (.snd (.bound 0))))))))

def cProof61 : P :=
  (.impElim cData10476 cProof59 cProof60)

theorem cAccepted61 : checkTyped inferRule cData9076 cData10459 cData9237 cProof61 = true :=
  (NativeJointStructuralComposition.impElim inferRule cData9076 cData10459 cData9237 cData10474 cData10476 cProof59 cProof60 (by rfl) cAccepted59 cAccepted60)
end Concise.NativeJointCompositionalCertificate
namespace Concise.NativeJointCompositionalCertificate
def proofChild : P → Nat → Option P
  | .absurd p, 0 | .conjLeft _ p, 0 | .conjRight _ p, 0
  | .impIntro p, 0 | .allIntro p, 0 | .allElim _ _ _ p, 0
  | .exIntro _ p, 0 | .eqSymm p, 0 | .funExt p, 0 => some p
  | .conjIntro p _, 0 | .impElim _ p _, 0 | .exElim _ _ p _, 0
  | .eqTrans _ p _, 0 | .eqSubst _ _ _ _ p _, 0 | .prodExt p _, 0 => some p
  | .conjIntro _ p, 1 | .impElim _ _ p, 1 | .exElim _ _ _ p, 1
  | .eqTrans _ _ p, 1 | .eqSubst _ _ _ _ _ p, 1 | .prodExt _ p, 1 => some p
  | _, _ => none
def proofAtPath : List Nat → P → Option P
  | [], p => some p
  | i :: rest, p => do proofAtPath rest (← proofChild p i)
theorem exact_actual_subtree : proofAtPath [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] NativeJointSpecificationLiteral.certificate = some cProof61 := rfl
end Concise.NativeJointCompositionalCertificate
#print axioms Concise.NativeJointCompositionalCertificate.cAccepted61
#print axioms Concise.NativeJointCompositionalCertificate.exact_actual_subtree
