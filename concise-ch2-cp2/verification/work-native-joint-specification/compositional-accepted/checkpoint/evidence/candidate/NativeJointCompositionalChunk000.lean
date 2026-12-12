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

def cData0 : List Ty :=
  []

def cData1 : List (TypedFormula cData0) :=
  []

def cData2 : Ty :=
  .boolean

def cData3 : List Ty :=
  [cData2]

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

def cData13 : List Ty :=
  [cData12, cData2]

def cData14 : List Ty :=
  [cData8, cData12, cData2]

def cData15 : Ty :=
  (.prod cData4 cData5)

def cData16 : Ty :=
  (.list cData15)

def cData17 : List Ty :=
  [cData16, cData8, cData12, cData2]

def cData18 : TypedTerm cData17 cData12 :=
  (.bound (.succ (.succ .zero)))

def cData19 : TypedTerm cData17 cData11 :=
  (.snd cData18)

def cData20 : TypedTerm cData17 cData10 :=
  (.snd cData19)

def cData21 : TypedTerm cData17 cData9 :=
  (.snd cData20)

def cData22 : TypedTerm cData17 cData8 :=
  (.bound (.succ .zero))

def cData23 : TypedTerm cData17 cData6 :=
  (.app cData21 cData22)

def cData24 : List Ty :=
  [cData5, cData16, cData8, cData12, cData2]

def cData25 : TypedTerm cData24 cData16 :=
  (.bound (.succ .zero))

def cData26 : List Ty :=
  [cData15, cData5, cData16, cData8, cData12, cData2]

def cData27 : TypedTerm cData26 cData15 :=
  (.bound .zero)

def cData28 : TypedTerm cData26 cData4 :=
  (.fst cData27)

def cData29 : TypedTerm cData26 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData30 : TypedTerm cData26 cData4 :=
  .one

def cData31 : TypedTerm cData26 cData5 :=
  (.bound (.succ .zero))

def cData32 : TypedTerm cData26 cData4 :=
  (.fst cData31)

def cData33 : TypedTerm cData26 cData5 :=
  (.snd cData27)

def cData34 : TypedTerm cData26 cData4 :=
  (.fst cData33)

def cData35 : TypedTerm cData26 cData4 :=
  (.star cData34)

def cData36 : TypedTerm cData26 cData4 :=
  (.mul cData32 cData35)

def cData37 : TypedTerm cData26 cData4 :=
  (.snd cData31)

def cData38 : TypedTerm cData26 cData4 :=
  (.snd cData33)

def cData39 : TypedTerm cData26 cData4 :=
  (.star cData38)

def cData40 : TypedTerm cData26 cData4 :=
  (.mul cData37 cData39)

def cData41 : TypedTerm cData26 cData4 :=
  (.add cData36 cData40)

def cData42 : TypedTerm cData26 cData4 :=
  (.add cData30 cData41)

def cData43 : TypedTerm cData26 cData4 :=
  (.mul cData42 cData42)

def cData44 : TypedTerm cData26 cData4 :=
  (.mul cData43 cData42)

def cData45 : TypedTerm cData26 cData4 :=
  (.neg cData41)

def cData46 : TypedTerm cData26 cData4 :=
  (.add cData30 cData45)

def cData47 : TypedTerm cData26 cData4 :=
  (.mul cData46 cData46)

def cData48 : TypedTerm cData26 cData4 :=
  (.mul cData47 cData46)

def cData49 : TypedTerm cData26 cData4 :=
  (.inv cData48)

def cData50 : TypedTerm cData26 cData4 :=
  (.ite cData29 cData44 cData49)

def cData51 : TypedTerm cData26 cData4 :=
  (.mul cData28 cData50)

def cData52 : TypedTerm cData24 cData4 :=
  (.sum cData25 cData51)

def cData53 : TypedTerm cData17 cData6 :=
  (.lam cData52)

def cData54 : TypedFormula cData17 :=
  (.eq cData23 cData53)

def cData55 : TypedFormula cData14 :=
  (.ex cData16 cData54)

def cData56 : TypedFormula cData13 :=
  (.all cData8 cData55)

def cData57 : TypedTerm cData13 cData12 :=
  (.bound .zero)

def cData58 : TypedTerm cData13 cData7 :=
  (.fst cData57)

def cData59 : List Ty :=
  [cData5, cData12, cData2]

def cData60 : List Ty :=
  [cData5, cData5, cData12, cData2]

def cData61 : TypedTerm cData60 cData2 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData62 : TypedTerm cData60 cData4 :=
  .one

def cData63 : TypedTerm cData60 cData5 :=
  (.bound (.succ .zero))

def cData64 : TypedTerm cData60 cData4 :=
  (.fst cData63)

def cData65 : TypedTerm cData60 cData5 :=
  (.bound .zero)

def cData66 : TypedTerm cData60 cData4 :=
  (.fst cData65)

def cData67 : TypedTerm cData60 cData4 :=
  (.star cData66)

def cData68 : TypedTerm cData60 cData4 :=
  (.mul cData64 cData67)

def cData69 : TypedTerm cData60 cData4 :=
  (.snd cData63)

def cData70 : TypedTerm cData60 cData4 :=
  (.snd cData65)

def cData71 : TypedTerm cData60 cData4 :=
  (.star cData70)

def cData72 : TypedTerm cData60 cData4 :=
  (.mul cData69 cData71)

def cData73 : TypedTerm cData60 cData4 :=
  (.add cData68 cData72)

def cData74 : TypedTerm cData60 cData4 :=
  (.add cData62 cData73)

def cData75 : TypedTerm cData60 cData4 :=
  (.mul cData74 cData74)

def cData76 : TypedTerm cData60 cData4 :=
  (.mul cData75 cData74)

def cData77 : TypedTerm cData60 cData4 :=
  (.neg cData73)

def cData78 : TypedTerm cData60 cData4 :=
  (.add cData62 cData77)

def cData79 : TypedTerm cData60 cData4 :=
  (.mul cData78 cData78)

def cData80 : TypedTerm cData60 cData4 :=
  (.mul cData79 cData78)

def cData81 : TypedTerm cData60 cData4 :=
  (.inv cData80)

def cData82 : TypedTerm cData60 cData4 :=
  (.ite cData61 cData76 cData81)

def cData83 : TypedTerm cData59 cData6 :=
  (.lam cData82)

def cData84 : TypedTerm cData13 cData7 :=
  (.lam cData83)

def cData85 : TypedFormula cData13 :=
  (.eq cData58 cData84)

def cData86 : TypedTerm cData13 cData11 :=
  (.snd cData57)

def cData87 : TypedTerm cData13 cData4 :=
  (.fst cData86)

def cData88 : TypedTerm cData13 cData4 :=
  (.star cData87)

def cData89 : TypedTerm cData13 cData4 :=
  (.mul cData88 cData87)

def cData90 : TypedTerm cData13 cData4 :=
  .one

def cData91 : TypedFormula cData13 :=
  (.eq cData89 cData90)

def cData92 : TypedTerm cData13 cData10 :=
  (.snd cData86)

def cData93 : TypedTerm cData13 cData5 :=
  (.fst cData92)

def cData94 : TypedTerm cData13 cData4 :=
  (.fst cData93)

def cData95 : TypedTerm cData13 cData4 :=
  (.star cData94)

def cData96 : TypedTerm cData13 cData4 :=
  (.mul cData95 cData94)

def cData97 : TypedTerm cData13 cData4 :=
  (.snd cData93)

def cData98 : TypedTerm cData13 cData4 :=
  (.star cData97)

def cData99 : TypedTerm cData13 cData4 :=
  (.mul cData98 cData97)

def cData100 : TypedTerm cData13 cData4 :=
  (.add cData96 cData99)

def cData101 : TypedFormula cData13 :=
  (.eq cData100 cData90)

def cData102 : TypedFormula cData13 :=
  (.conj cData91 cData101)

def cData103 : TypedFormula cData13 :=
  (.conj cData85 cData102)

def cData104 : TypedFormula cData13 :=
  (.conj cData56 cData103)

def cData105 : Ty :=
  (.prod cData7 cData12)

def cData106 : List Ty :=
  [cData105, cData12, cData2]

def cData107 : List Ty :=
  [cData8, cData105, cData12, cData2]

def cData108 : List Ty :=
  [cData16, cData8, cData105, cData12, cData2]

def cData109 : TypedTerm cData108 cData105 :=
  (.bound (.succ (.succ .zero)))

def cData110 : TypedTerm cData108 cData12 :=
  (.snd cData109)

def cData111 : TypedTerm cData108 cData11 :=
  (.snd cData110)

def cData112 : TypedTerm cData108 cData10 :=
  (.snd cData111)

def cData113 : TypedTerm cData108 cData9 :=
  (.snd cData112)

def cData114 : TypedTerm cData108 cData8 :=
  (.bound (.succ .zero))

def cData115 : TypedTerm cData108 cData6 :=
  (.app cData113 cData114)

def cData116 : List Ty :=
  [cData5, cData16, cData8, cData105, cData12, cData2]

def cData117 : TypedTerm cData116 cData16 :=
  (.bound (.succ .zero))

def cData118 : List Ty :=
  [cData15, cData5, cData16, cData8, cData105, cData12, cData2]

def cData119 : TypedTerm cData118 cData15 :=
  (.bound .zero)

def cData120 : TypedTerm cData118 cData4 :=
  (.fst cData119)

def cData121 : TypedTerm cData118 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData122 : TypedTerm cData118 cData4 :=
  .one

def cData123 : TypedTerm cData118 cData5 :=
  (.bound (.succ .zero))

def cData124 : TypedTerm cData118 cData4 :=
  (.fst cData123)

def cData125 : TypedTerm cData118 cData5 :=
  (.snd cData119)

def cData126 : TypedTerm cData118 cData4 :=
  (.fst cData125)

def cData127 : TypedTerm cData118 cData4 :=
  (.star cData126)

def cData128 : TypedTerm cData118 cData4 :=
  (.mul cData124 cData127)

def cData129 : TypedTerm cData118 cData4 :=
  (.snd cData123)

def cData130 : TypedTerm cData118 cData4 :=
  (.snd cData125)

def cData131 : TypedTerm cData118 cData4 :=
  (.star cData130)

def cData132 : TypedTerm cData118 cData4 :=
  (.mul cData129 cData131)

def cData133 : TypedTerm cData118 cData4 :=
  (.add cData128 cData132)

def cData134 : TypedTerm cData118 cData4 :=
  (.add cData122 cData133)

def cData135 : TypedTerm cData118 cData4 :=
  (.mul cData134 cData134)

def cData136 : TypedTerm cData118 cData4 :=
  (.mul cData135 cData134)

def cData137 : TypedTerm cData118 cData4 :=
  (.neg cData133)

def cData138 : TypedTerm cData118 cData4 :=
  (.add cData122 cData137)

def cData139 : TypedTerm cData118 cData4 :=
  (.mul cData138 cData138)

def cData140 : TypedTerm cData118 cData4 :=
  (.mul cData139 cData138)

def cData141 : TypedTerm cData118 cData4 :=
  (.inv cData140)

def cData142 : TypedTerm cData118 cData4 :=
  (.ite cData121 cData136 cData141)

def cData143 : TypedTerm cData118 cData4 :=
  (.mul cData120 cData142)

def cData144 : TypedTerm cData116 cData4 :=
  (.sum cData117 cData143)

def cData145 : TypedTerm cData108 cData6 :=
  (.lam cData144)

def cData146 : TypedFormula cData108 :=
  (.eq cData115 cData145)

def cData147 : TypedFormula cData107 :=
  (.ex cData16 cData146)

def cData148 : TypedFormula cData106 :=
  (.all cData8 cData147)

def cData149 : TypedTerm cData106 cData12 :=
  (.bound (.succ .zero))

def cData150 : TypedTerm cData106 cData7 :=
  (.fst cData149)

def cData151 : List Ty :=
  [cData5, cData105, cData12, cData2]

def cData152 : List Ty :=
  [cData5, cData5, cData105, cData12, cData2]

def cData153 : TypedTerm cData152 cData2 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData154 : TypedTerm cData152 cData4 :=
  .one

def cData155 : TypedTerm cData152 cData5 :=
  (.bound (.succ .zero))

def cData156 : TypedTerm cData152 cData4 :=
  (.fst cData155)

def cData157 : TypedTerm cData152 cData5 :=
  (.bound .zero)

def cData158 : TypedTerm cData152 cData4 :=
  (.fst cData157)

def cData159 : TypedTerm cData152 cData4 :=
  (.star cData158)

def cData160 : TypedTerm cData152 cData4 :=
  (.mul cData156 cData159)

def cData161 : TypedTerm cData152 cData4 :=
  (.snd cData155)

def cData162 : TypedTerm cData152 cData4 :=
  (.snd cData157)

def cData163 : TypedTerm cData152 cData4 :=
  (.star cData162)

def cData164 : TypedTerm cData152 cData4 :=
  (.mul cData161 cData163)

def cData165 : TypedTerm cData152 cData4 :=
  (.add cData160 cData164)

def cData166 : TypedTerm cData152 cData4 :=
  (.add cData154 cData165)

def cData167 : TypedTerm cData152 cData4 :=
  (.mul cData166 cData166)

def cData168 : TypedTerm cData152 cData4 :=
  (.mul cData167 cData166)

def cData169 : TypedTerm cData152 cData4 :=
  (.neg cData165)

def cData170 : TypedTerm cData152 cData4 :=
  (.add cData154 cData169)

def cData171 : TypedTerm cData152 cData4 :=
  (.mul cData170 cData170)

def cData172 : TypedTerm cData152 cData4 :=
  (.mul cData171 cData170)

def cData173 : TypedTerm cData152 cData4 :=
  (.inv cData172)

def cData174 : TypedTerm cData152 cData4 :=
  (.ite cData153 cData168 cData173)

def cData175 : TypedTerm cData151 cData6 :=
  (.lam cData174)

def cData176 : TypedTerm cData106 cData7 :=
  (.lam cData175)

def cData177 : TypedFormula cData106 :=
  (.eq cData150 cData176)

def cData178 : TypedTerm cData106 cData11 :=
  (.snd cData149)

def cData179 : TypedTerm cData106 cData4 :=
  (.fst cData178)

def cData180 : TypedTerm cData106 cData4 :=
  (.star cData179)

def cData181 : TypedTerm cData106 cData4 :=
  (.mul cData180 cData179)

def cData182 : TypedTerm cData106 cData4 :=
  .one

def cData183 : TypedFormula cData106 :=
  (.eq cData181 cData182)

def cData184 : TypedTerm cData106 cData10 :=
  (.snd cData178)

def cData185 : TypedTerm cData106 cData5 :=
  (.fst cData184)

def cData186 : TypedTerm cData106 cData4 :=
  (.fst cData185)

def cData187 : TypedTerm cData106 cData4 :=
  (.star cData186)

def cData188 : TypedTerm cData106 cData4 :=
  (.mul cData187 cData186)

def cData189 : TypedTerm cData106 cData4 :=
  (.snd cData185)

def cData190 : TypedTerm cData106 cData4 :=
  (.star cData189)

def cData191 : TypedTerm cData106 cData4 :=
  (.mul cData190 cData189)

def cData192 : TypedTerm cData106 cData4 :=
  (.add cData188 cData191)

def cData193 : TypedFormula cData106 :=
  (.eq cData192 cData182)

def cData194 : TypedFormula cData106 :=
  (.conj cData183 cData193)

def cData195 : TypedFormula cData106 :=
  (.conj cData177 cData194)

def cData196 : TypedTerm cData151 cData12 :=
  (.bound (.succ (.succ .zero)))

def cData197 : TypedTerm cData151 cData11 :=
  (.snd cData196)

def cData198 : TypedTerm cData151 cData10 :=
  (.snd cData197)

def cData199 : TypedTerm cData151 cData5 :=
  (.fst cData198)

def cData200 : TypedTerm cData151 cData4 :=
  (.fst cData199)

def cData201 : TypedTerm cData151 cData4 :=
  (.star cData200)

def cData202 : TypedTerm cData151 cData5 :=
  (.bound .zero)

def cData203 : TypedTerm cData151 cData4 :=
  (.fst cData202)

def cData204 : TypedTerm cData151 cData4 :=
  (.mul cData201 cData203)

def cData205 : TypedTerm cData151 cData4 :=
  (.snd cData199)

def cData206 : TypedTerm cData151 cData4 :=
  (.star cData205)

def cData207 : TypedTerm cData151 cData4 :=
  (.snd cData202)

def cData208 : TypedTerm cData151 cData4 :=
  (.mul cData206 cData207)

def cData209 : TypedTerm cData151 cData4 :=
  (.add cData204 cData208)

def cData210 : TypedTerm cData151 cData4 :=
  .zero

def cData211 : TypedFormula cData151 :=
  (.eq cData209 cData210)

def cData212 : TypedTerm cData151 cData4 :=
  (.mul cData200 cData207)

def cData213 : TypedTerm cData151 cData4 :=
  (.mul cData205 cData203)

def cData214 : TypedTerm cData151 cData4 :=
  (.neg cData213)

def cData215 : TypedTerm cData151 cData4 :=
  (.add cData212 cData214)

def cData216 : TypedTerm cData151 cData4 :=
  (.fst cData197)

def cData217 : TypedFormula cData151 :=
  (.eq cData215 cData216)

def cData218 : TypedFormula cData151 :=
  (.conj cData211 cData217)

def cData219 : TypedTerm cData151 cData105 :=
  (.bound (.succ .zero))

def cData220 : TypedTerm cData151 cData7 :=
  (.fst cData219)

def cData221 : List Ty :=
  [cData5, cData5, cData5, cData105, cData12, cData2]

def cData222 : TypedTerm cData221 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData223 : TypedTerm cData221 cData7 :=
  (.fst cData222)

def cData224 : TypedTerm cData221 cData11 :=
  (.snd cData222)

def cData225 : TypedTerm cData221 cData10 :=
  (.snd cData224)

def cData226 : TypedTerm cData221 cData5 :=
  (.fst cData225)

def cData227 : TypedTerm cData221 cData4 :=
  (.fst cData226)

def cData228 : TypedTerm cData221 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData229 : TypedTerm cData221 cData4 :=
  (.fst cData228)

def cData230 : TypedTerm cData221 cData4 :=
  (.star cData229)

def cData231 : TypedTerm cData221 cData4 :=
  (.mul cData227 cData230)

def cData232 : TypedTerm cData221 cData4 :=
  (.star cData227)

def cData233 : TypedTerm cData221 cData4 :=
  (.mul cData229 cData232)

def cData234 : TypedTerm cData221 cData4 :=
  (.neg cData233)

def cData235 : TypedTerm cData221 cData4 :=
  (.add cData231 cData234)

def cData236 : TypedTerm cData221 cData4 :=
  (.snd cData226)

def cData237 : TypedTerm cData221 cData4 :=
  (.snd cData228)

def cData238 : TypedTerm cData221 cData4 :=
  (.star cData237)

def cData239 : TypedTerm cData221 cData4 :=
  (.mul cData236 cData238)

def cData240 : TypedTerm cData221 cData4 :=
  (.star cData236)

def cData241 : TypedTerm cData221 cData4 :=
  (.mul cData237 cData240)

def cData242 : TypedTerm cData221 cData4 :=
  (.neg cData241)

def cData243 : TypedTerm cData221 cData4 :=
  (.add cData239 cData242)

def cData244 : TypedTerm cData221 cData4 :=
  (.add cData235 cData243)

def cData245 : TypedTerm cData221 cData4 :=
  (.add cData235 cData244)

def cData246 : TypedTerm cData221 cData5 :=
  (.bound (.succ .zero))

def cData247 : TypedTerm cData221 cData4 :=
  (.fst cData246)

def cData248 : TypedTerm cData221 cData4 :=
  (.mul cData245 cData247)

def cData249 : TypedTerm cData221 cData4 :=
  (.mul cData227 cData238)

def cData250 : TypedTerm cData221 cData4 :=
  (.mul cData229 cData240)

def cData251 : TypedTerm cData221 cData4 :=
  (.neg cData250)

def cData252 : TypedTerm cData221 cData4 :=
  (.add cData249 cData251)

def cData253 : TypedTerm cData221 cData4 :=
  (.snd cData246)

def cData254 : TypedTerm cData221 cData4 :=
  (.mul cData252 cData253)

def cData255 : TypedTerm cData221 cData4 :=
  (.add cData248 cData254)

def cData256 : TypedTerm cData221 cData4 :=
  (.mul cData236 cData230)

def cData257 : TypedTerm cData221 cData4 :=
  (.mul cData237 cData232)

def cData258 : TypedTerm cData221 cData4 :=
  (.neg cData257)

def cData259 : TypedTerm cData221 cData4 :=
  (.add cData256 cData258)

def cData260 : TypedTerm cData221 cData4 :=
  (.mul cData259 cData247)

def cData261 : TypedTerm cData221 cData4 :=
  (.add cData243 cData244)

def cData262 : TypedTerm cData221 cData4 :=
  (.mul cData261 cData253)

def cData263 : TypedTerm cData221 cData4 :=
  (.add cData260 cData262)

def cData264 : TypedTerm cData221 cData5 :=
  (.pair cData255 cData263)

def cData265 : TypedTerm cData221 cData6 :=
  (.app cData223 cData264)

def cData266 : TypedTerm cData221 cData5 :=
  (.bound .zero)

def cData267 : TypedTerm cData221 cData4 :=
  (.fst cData266)

def cData268 : TypedTerm cData221 cData4 :=
  (.mul cData245 cData267)

def cData269 : TypedTerm cData221 cData4 :=
  (.snd cData266)

def cData270 : TypedTerm cData221 cData4 :=
  (.mul cData252 cData269)

def cData271 : TypedTerm cData221 cData4 :=
  (.add cData268 cData270)

def cData272 : TypedTerm cData221 cData4 :=
  (.mul cData259 cData267)

def cData273 : TypedTerm cData221 cData4 :=
  (.mul cData261 cData269)

def cData274 : TypedTerm cData221 cData4 :=
  (.add cData272 cData273)

def cData275 : TypedTerm cData221 cData5 :=
  (.pair cData271 cData274)

def cData276 : TypedTerm cData221 cData4 :=
  (.app cData265 cData275)

def cData277 : TypedTerm cData152 cData6 :=
  (.lam cData276)

def cData278 : TypedTerm cData151 cData7 :=
  (.lam cData277)

def cData279 : TypedFormula cData151 :=
  (.eq cData220 cData278)

def cData280 : TypedTerm cData151 cData12 :=
  (.snd cData219)

def cData281 : TypedTerm cData151 cData7 :=
  (.fst cData280)

def cData282 : TypedFormula cData151 :=
  (.eq cData281 cData220)

def cData283 : TypedTerm cData151 cData11 :=
  (.snd cData280)

def cData284 : TypedTerm cData151 cData4 :=
  (.fst cData283)

def cData285 : TypedFormula cData151 :=
  (.eq cData284 cData216)

def cData286 : TypedTerm cData151 cData10 :=
  (.snd cData283)

def cData287 : TypedTerm cData151 cData5 :=
  (.fst cData286)

def cData288 : TypedTerm cData151 cData4 :=
  (.star cData203)

def cData289 : TypedTerm cData151 cData4 :=
  (.mul cData200 cData288)

def cData290 : TypedTerm cData151 cData4 :=
  (.mul cData203 cData201)

def cData291 : TypedTerm cData151 cData4 :=
  (.neg cData290)

def cData292 : TypedTerm cData151 cData4 :=
  (.add cData289 cData291)

def cData293 : TypedTerm cData151 cData4 :=
  (.star cData207)

def cData294 : TypedTerm cData151 cData4 :=
  (.mul cData205 cData293)

def cData295 : TypedTerm cData151 cData4 :=
  (.mul cData207 cData206)

def cData296 : TypedTerm cData151 cData4 :=
  (.neg cData295)

def cData297 : TypedTerm cData151 cData4 :=
  (.add cData294 cData296)

def cData298 : TypedTerm cData151 cData4 :=
  (.add cData292 cData297)

def cData299 : TypedTerm cData151 cData4 :=
  (.add cData292 cData298)

def cData300 : TypedTerm cData151 cData4 :=
  (.mul cData299 cData200)

def cData301 : TypedTerm cData151 cData4 :=
  (.mul cData200 cData293)

def cData302 : TypedTerm cData151 cData4 :=
  (.mul cData203 cData206)

def cData303 : TypedTerm cData151 cData4 :=
  (.neg cData302)

def cData304 : TypedTerm cData151 cData4 :=
  (.add cData301 cData303)

def cData305 : TypedTerm cData151 cData4 :=
  (.mul cData304 cData205)

def cData306 : TypedTerm cData151 cData4 :=
  (.add cData300 cData305)

def cData307 : TypedTerm cData151 cData4 :=
  (.mul cData205 cData288)

def cData308 : TypedTerm cData151 cData4 :=
  (.mul cData207 cData201)

def cData309 : TypedTerm cData151 cData4 :=
  (.neg cData308)

def cData310 : TypedTerm cData151 cData4 :=
  (.add cData307 cData309)

def cData311 : TypedTerm cData151 cData4 :=
  (.mul cData310 cData200)

def cData312 : TypedTerm cData151 cData4 :=
  (.add cData297 cData298)

def cData313 : TypedTerm cData151 cData4 :=
  (.mul cData312 cData205)

def cData314 : TypedTerm cData151 cData4 :=
  (.add cData311 cData313)

def cData315 : TypedTerm cData151 cData5 :=
  (.pair cData306 cData314)

def cData316 : TypedFormula cData151 :=
  (.eq cData287 cData315)

def cData317 : List Ty :=
  [cData8, cData5, cData105, cData12, cData2]

def cData318 : List Ty :=
  [cData16, cData8, cData5, cData105, cData12, cData2]

def cData319 : TypedTerm cData318 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData320 : TypedTerm cData318 cData11 :=
  (.snd cData319)

def cData321 : TypedTerm cData318 cData10 :=
  (.snd cData320)

def cData322 : TypedTerm cData318 cData9 :=
  (.snd cData321)

def cData323 : TypedTerm cData318 cData8 :=
  (.bound (.succ .zero))

def cData324 : TypedTerm cData318 cData6 :=
  (.app cData322 cData323)

def cData325 : List Ty :=
  [cData5, cData16, cData8, cData5, cData105, cData12, cData2]

def cData326 : TypedTerm cData325 cData16 :=
  (.bound (.succ .zero))

def cData327 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData105, cData12, cData2]

def cData328 : TypedTerm cData327 cData15 :=
  (.bound .zero)

def cData329 : TypedTerm cData327 cData4 :=
  (.fst cData328)

def cData330 : TypedTerm cData327 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData331 : TypedTerm cData327 cData4 :=
  .one

def cData332 : TypedTerm cData327 cData5 :=
  (.bound (.succ .zero))

def cData333 : TypedTerm cData327 cData4 :=
  (.fst cData332)

def cData334 : TypedTerm cData327 cData5 :=
  (.snd cData328)

def cData335 : TypedTerm cData327 cData4 :=
  (.fst cData334)

def cData336 : TypedTerm cData327 cData4 :=
  (.star cData335)

def cData337 : TypedTerm cData327 cData4 :=
  (.mul cData333 cData336)

def cData338 : TypedTerm cData327 cData4 :=
  (.snd cData332)

def cData339 : TypedTerm cData327 cData4 :=
  (.snd cData334)

def cData340 : TypedTerm cData327 cData4 :=
  (.star cData339)

def cData341 : TypedTerm cData327 cData4 :=
  (.mul cData338 cData340)

def cData342 : TypedTerm cData327 cData4 :=
  (.add cData337 cData341)

def cData343 : TypedTerm cData327 cData4 :=
  (.add cData331 cData342)

def cData344 : TypedTerm cData327 cData4 :=
  (.mul cData343 cData343)

def cData345 : TypedTerm cData327 cData4 :=
  (.mul cData344 cData343)

def cData346 : TypedTerm cData327 cData4 :=
  (.neg cData342)

def cData347 : TypedTerm cData327 cData4 :=
  (.add cData331 cData346)

def cData348 : TypedTerm cData327 cData4 :=
  (.mul cData347 cData347)

def cData349 : TypedTerm cData327 cData4 :=
  (.mul cData348 cData347)

def cData350 : TypedTerm cData327 cData4 :=
  (.inv cData349)

def cData351 : TypedTerm cData327 cData4 :=
  (.ite cData330 cData345 cData350)

def cData352 : TypedTerm cData327 cData4 :=
  (.mul cData329 cData351)

def cData353 : TypedTerm cData325 cData4 :=
  (.sum cData326 cData352)

def cData354 : TypedTerm cData318 cData6 :=
  (.lam cData353)

def cData355 : TypedFormula cData318 :=
  (.eq cData324 cData354)

def cData356 : TypedTerm cData318 cData105 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData357 : TypedTerm cData318 cData12 :=
  (.snd cData356)

def cData358 : TypedTerm cData318 cData11 :=
  (.snd cData357)

def cData359 : TypedTerm cData318 cData10 :=
  (.snd cData358)

def cData360 : TypedTerm cData318 cData9 :=
  (.snd cData359)

def cData361 : TypedTerm cData318 cData6 :=
  (.app cData360 cData323)

def cData362 : TypedTerm cData327 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData363 : TypedTerm cData327 cData11 :=
  (.snd cData362)

def cData364 : TypedTerm cData327 cData10 :=
  (.snd cData363)

def cData365 : TypedTerm cData327 cData5 :=
  (.fst cData364)

def cData366 : TypedTerm cData327 cData4 :=
  (.fst cData365)

def cData367 : TypedTerm cData327 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData368 : TypedTerm cData327 cData4 :=
  (.fst cData367)

def cData369 : TypedTerm cData327 cData4 :=
  (.star cData368)

def cData370 : TypedTerm cData327 cData4 :=
  (.mul cData366 cData369)

def cData371 : TypedTerm cData327 cData4 :=
  (.star cData366)

def cData372 : TypedTerm cData327 cData4 :=
  (.mul cData368 cData371)

def cData373 : TypedTerm cData327 cData4 :=
  (.neg cData372)

def cData374 : TypedTerm cData327 cData4 :=
  (.add cData370 cData373)

def cData375 : TypedTerm cData327 cData4 :=
  (.snd cData365)

def cData376 : TypedTerm cData327 cData4 :=
  (.snd cData367)

def cData377 : TypedTerm cData327 cData4 :=
  (.star cData376)

def cData378 : TypedTerm cData327 cData4 :=
  (.mul cData375 cData377)

def cData379 : TypedTerm cData327 cData4 :=
  (.star cData375)

def cData380 : TypedTerm cData327 cData4 :=
  (.mul cData376 cData379)

def cData381 : TypedTerm cData327 cData4 :=
  (.neg cData380)

def cData382 : TypedTerm cData327 cData4 :=
  (.add cData378 cData381)

def cData383 : TypedTerm cData327 cData4 :=
  (.add cData374 cData382)

def cData384 : TypedTerm cData327 cData4 :=
  (.add cData374 cData383)

def cData385 : TypedTerm cData327 cData4 :=
  (.mul cData384 cData335)

def cData386 : TypedTerm cData327 cData4 :=
  (.mul cData366 cData377)

def cData387 : TypedTerm cData327 cData4 :=
  (.mul cData368 cData379)

def cData388 : TypedTerm cData327 cData4 :=
  (.neg cData387)

def cData389 : TypedTerm cData327 cData4 :=
  (.add cData386 cData388)

def cData390 : TypedTerm cData327 cData4 :=
  (.mul cData389 cData339)

def cData391 : TypedTerm cData327 cData4 :=
  (.add cData385 cData390)

def cData392 : TypedTerm cData327 cData4 :=
  (.mul cData375 cData369)

def cData393 : TypedTerm cData327 cData4 :=
  (.mul cData376 cData371)

def cData394 : TypedTerm cData327 cData4 :=
  (.neg cData393)

def cData395 : TypedTerm cData327 cData4 :=
  (.add cData392 cData394)

def cData396 : TypedTerm cData327 cData4 :=
  (.mul cData395 cData335)

def cData397 : TypedTerm cData327 cData4 :=
  (.add cData382 cData383)

def cData398 : TypedTerm cData327 cData4 :=
  (.mul cData397 cData339)

def cData399 : TypedTerm cData327 cData4 :=
  (.add cData396 cData398)

def cData400 : TypedTerm cData327 cData5 :=
  (.pair cData391 cData399)

def cData401 : TypedTerm cData327 cData4 :=
  (.fst cData400)

def cData402 : TypedTerm cData327 cData4 :=
  (.star cData401)

def cData403 : TypedTerm cData327 cData4 :=
  (.mul cData333 cData402)

def cData404 : TypedTerm cData327 cData4 :=
  (.snd cData400)

def cData405 : TypedTerm cData327 cData4 :=
  (.star cData404)

def cData406 : TypedTerm cData327 cData4 :=
  (.mul cData338 cData405)

def cData407 : TypedTerm cData327 cData4 :=
  (.add cData403 cData406)

def cData408 : TypedTerm cData327 cData4 :=
  (.add cData331 cData407)

def cData409 : TypedTerm cData327 cData4 :=
  (.mul cData408 cData408)

def cData410 : TypedTerm cData327 cData4 :=
  (.mul cData409 cData408)

def cData411 : TypedTerm cData327 cData4 :=
  (.neg cData407)

def cData412 : TypedTerm cData327 cData4 :=
  (.add cData331 cData411)

def cData413 : TypedTerm cData327 cData4 :=
  (.mul cData412 cData412)

def cData414 : TypedTerm cData327 cData4 :=
  (.mul cData413 cData412)

def cData415 : TypedTerm cData327 cData4 :=
  (.inv cData414)

def cData416 : TypedTerm cData327 cData4 :=
  (.ite cData330 cData410 cData415)

def cData417 : TypedTerm cData327 cData4 :=
  (.mul cData329 cData416)

def cData418 : TypedTerm cData325 cData4 :=
  (.sum cData326 cData417)

def cData419 : TypedTerm cData318 cData6 :=
  (.lam cData418)

def cData420 : TypedFormula cData318 :=
  (.eq cData361 cData419)

def cData421 : TypedFormula cData318 :=
  (.imp cData355 cData420)

def cData422 : TypedFormula cData317 :=
  (.all cData16 cData421)

def cData423 : TypedFormula cData151 :=
  (.all cData8 cData422)

def cData424 : TypedFormula cData151 :=
  (.conj cData316 cData423)

def cData425 : TypedFormula cData151 :=
  (.conj cData285 cData424)

def cData426 : TypedFormula cData151 :=
  (.conj cData282 cData425)

def cData427 : TypedFormula cData151 :=
  (.conj cData279 cData426)

def cData428 : TypedFormula cData151 :=
  (.conj cData218 cData427)

def cData429 : TypedFormula cData106 :=
  (.ex cData5 cData428)

def cData430 : TypedFormula cData106 :=
  (.conj cData195 cData429)

def cData431 : TypedFormula cData106 :=
  (.conj cData148 cData430)

def cData432 : List Ty :=
  [cData105, cData105, cData12, cData2]

def cData433 : List Ty :=
  [cData8, cData105, cData105, cData12, cData2]

def cData434 : List Ty :=
  [cData16, cData8, cData105, cData105, cData12, cData2]

def cData435 : TypedTerm cData434 cData105 :=
  (.bound (.succ (.succ .zero)))

def cData436 : TypedTerm cData434 cData12 :=
  (.snd cData435)

def cData437 : TypedTerm cData434 cData11 :=
  (.snd cData436)

def cData438 : TypedTerm cData434 cData10 :=
  (.snd cData437)

def cData439 : TypedTerm cData434 cData9 :=
  (.snd cData438)

def cData440 : TypedTerm cData434 cData8 :=
  (.bound (.succ .zero))

def cData441 : TypedTerm cData434 cData6 :=
  (.app cData439 cData440)

def cData442 : List Ty :=
  [cData5, cData16, cData8, cData105, cData105, cData12, cData2]

def cData443 : TypedTerm cData442 cData16 :=
  (.bound (.succ .zero))

def cData444 : List Ty :=
  [cData15, cData5, cData16, cData8, cData105, cData105, cData12, cData2]

def cData445 : TypedTerm cData444 cData15 :=
  (.bound .zero)

def cData446 : TypedTerm cData444 cData4 :=
  (.fst cData445)

def cData447 : TypedTerm cData444 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData448 : TypedTerm cData444 cData4 :=
  .one

def cData449 : TypedTerm cData444 cData5 :=
  (.bound (.succ .zero))

def cData450 : TypedTerm cData444 cData4 :=
  (.fst cData449)

def cData451 : TypedTerm cData444 cData5 :=
  (.snd cData445)

def cData452 : TypedTerm cData444 cData4 :=
  (.fst cData451)

def cData453 : TypedTerm cData444 cData4 :=
  (.star cData452)

def cData454 : TypedTerm cData444 cData4 :=
  (.mul cData450 cData453)

def cData455 : TypedTerm cData444 cData4 :=
  (.snd cData449)

def cData456 : TypedTerm cData444 cData4 :=
  (.snd cData451)

def cData457 : TypedTerm cData444 cData4 :=
  (.star cData456)

def cData458 : TypedTerm cData444 cData4 :=
  (.mul cData455 cData457)

def cData459 : TypedTerm cData444 cData4 :=
  (.add cData454 cData458)

def cData460 : TypedTerm cData444 cData4 :=
  (.add cData448 cData459)

def cData461 : TypedTerm cData444 cData4 :=
  (.mul cData460 cData460)

def cData462 : TypedTerm cData444 cData4 :=
  (.mul cData461 cData460)

def cData463 : TypedTerm cData444 cData4 :=
  (.neg cData459)

def cData464 : TypedTerm cData444 cData4 :=
  (.add cData448 cData463)

def cData465 : TypedTerm cData444 cData4 :=
  (.mul cData464 cData464)

def cData466 : TypedTerm cData444 cData4 :=
  (.mul cData465 cData464)

def cData467 : TypedTerm cData444 cData4 :=
  (.inv cData466)

def cData468 : TypedTerm cData444 cData4 :=
  (.ite cData447 cData462 cData467)

def cData469 : TypedTerm cData444 cData4 :=
  (.mul cData446 cData468)

def cData470 : TypedTerm cData442 cData4 :=
  (.sum cData443 cData469)

def cData471 : TypedTerm cData434 cData6 :=
  (.lam cData470)

def cData472 : TypedFormula cData434 :=
  (.eq cData441 cData471)

def cData473 : TypedFormula cData433 :=
  (.ex cData16 cData472)

def cData474 : TypedFormula cData432 :=
  (.all cData8 cData473)

def cData475 : TypedTerm cData432 cData12 :=
  (.bound (.succ (.succ .zero)))

def cData476 : TypedTerm cData432 cData7 :=
  (.fst cData475)

def cData477 : List Ty :=
  [cData5, cData105, cData105, cData12, cData2]

def cData478 : List Ty :=
  [cData5, cData5, cData105, cData105, cData12, cData2]

def cData479 : TypedTerm cData478 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData480 : TypedTerm cData478 cData4 :=
  .one

def cData481 : TypedTerm cData478 cData5 :=
  (.bound (.succ .zero))

def cData482 : TypedTerm cData478 cData4 :=
  (.fst cData481)

def cData483 : TypedTerm cData478 cData5 :=
  (.bound .zero)

def cData484 : TypedTerm cData478 cData4 :=
  (.fst cData483)

def cData485 : TypedTerm cData478 cData4 :=
  (.star cData484)

def cData486 : TypedTerm cData478 cData4 :=
  (.mul cData482 cData485)

def cData487 : TypedTerm cData478 cData4 :=
  (.snd cData481)

def cData488 : TypedTerm cData478 cData4 :=
  (.snd cData483)

def cData489 : TypedTerm cData478 cData4 :=
  (.star cData488)

def cData490 : TypedTerm cData478 cData4 :=
  (.mul cData487 cData489)

def cData491 : TypedTerm cData478 cData4 :=
  (.add cData486 cData490)

def cData492 : TypedTerm cData478 cData4 :=
  (.add cData480 cData491)

def cData493 : TypedTerm cData478 cData4 :=
  (.mul cData492 cData492)

def cData494 : TypedTerm cData478 cData4 :=
  (.mul cData493 cData492)

def cData495 : TypedTerm cData478 cData4 :=
  (.neg cData491)

def cData496 : TypedTerm cData478 cData4 :=
  (.add cData480 cData495)

def cData497 : TypedTerm cData478 cData4 :=
  (.mul cData496 cData496)

def cData498 : TypedTerm cData478 cData4 :=
  (.mul cData497 cData496)

def cData499 : TypedTerm cData478 cData4 :=
  (.inv cData498)

def cData500 : TypedTerm cData478 cData4 :=
  (.ite cData479 cData494 cData499)

def cData501 : TypedTerm cData477 cData6 :=
  (.lam cData500)

def cData502 : TypedTerm cData432 cData7 :=
  (.lam cData501)

def cData503 : TypedFormula cData432 :=
  (.eq cData476 cData502)

def cData504 : TypedTerm cData432 cData11 :=
  (.snd cData475)

def cData505 : TypedTerm cData432 cData4 :=
  (.fst cData504)

def cData506 : TypedTerm cData432 cData4 :=
  (.star cData505)

def cData507 : TypedTerm cData432 cData4 :=
  (.mul cData506 cData505)

def cData508 : TypedTerm cData432 cData4 :=
  .one

def cData509 : TypedFormula cData432 :=
  (.eq cData507 cData508)

def cData510 : TypedTerm cData432 cData10 :=
  (.snd cData504)

def cData511 : TypedTerm cData432 cData5 :=
  (.fst cData510)

def cData512 : TypedTerm cData432 cData4 :=
  (.fst cData511)

def cData513 : TypedTerm cData432 cData4 :=
  (.star cData512)

def cData514 : TypedTerm cData432 cData4 :=
  (.mul cData513 cData512)

def cData515 : TypedTerm cData432 cData4 :=
  (.snd cData511)

def cData516 : TypedTerm cData432 cData4 :=
  (.star cData515)

def cData517 : TypedTerm cData432 cData4 :=
  (.mul cData516 cData515)

def cData518 : TypedTerm cData432 cData4 :=
  (.add cData514 cData517)

def cData519 : TypedFormula cData432 :=
  (.eq cData518 cData508)

def cData520 : TypedFormula cData432 :=
  (.conj cData509 cData519)

def cData521 : TypedFormula cData432 :=
  (.conj cData503 cData520)

def cData522 : TypedTerm cData477 cData12 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData523 : TypedTerm cData477 cData11 :=
  (.snd cData522)

def cData524 : TypedTerm cData477 cData10 :=
  (.snd cData523)

def cData525 : TypedTerm cData477 cData5 :=
  (.fst cData524)

def cData526 : TypedTerm cData477 cData4 :=
  (.fst cData525)

def cData527 : TypedTerm cData477 cData4 :=
  (.star cData526)

def cData528 : TypedTerm cData477 cData5 :=
  (.bound .zero)

def cData529 : TypedTerm cData477 cData4 :=
  (.fst cData528)

def cData530 : TypedTerm cData477 cData4 :=
  (.mul cData527 cData529)

def cData531 : TypedTerm cData477 cData4 :=
  (.snd cData525)

def cData532 : TypedTerm cData477 cData4 :=
  (.star cData531)

def cData533 : TypedTerm cData477 cData4 :=
  (.snd cData528)

def cData534 : TypedTerm cData477 cData4 :=
  (.mul cData532 cData533)

def cData535 : TypedTerm cData477 cData4 :=
  (.add cData530 cData534)

def cData536 : TypedTerm cData477 cData4 :=
  .zero

def cData537 : TypedFormula cData477 :=
  (.eq cData535 cData536)

def cData538 : TypedTerm cData477 cData4 :=
  (.mul cData526 cData533)

def cData539 : TypedTerm cData477 cData4 :=
  (.mul cData531 cData529)

def cData540 : TypedTerm cData477 cData4 :=
  (.neg cData539)

def cData541 : TypedTerm cData477 cData4 :=
  (.add cData538 cData540)

def cData542 : TypedTerm cData477 cData4 :=
  (.fst cData523)

def cData543 : TypedFormula cData477 :=
  (.eq cData541 cData542)

def cData544 : TypedFormula cData477 :=
  (.conj cData537 cData543)

def cData545 : TypedTerm cData477 cData105 :=
  (.bound (.succ .zero))

def cData546 : TypedTerm cData477 cData7 :=
  (.fst cData545)

def cData547 : List Ty :=
  [cData5, cData5, cData5, cData105, cData105, cData12, cData2]

def cData548 : TypedTerm cData547 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData549 : TypedTerm cData547 cData7 :=
  (.fst cData548)

def cData550 : TypedTerm cData547 cData11 :=
  (.snd cData548)

def cData551 : TypedTerm cData547 cData10 :=
  (.snd cData550)

def cData552 : TypedTerm cData547 cData5 :=
  (.fst cData551)

def cData553 : TypedTerm cData547 cData4 :=
  (.fst cData552)

def cData554 : TypedTerm cData547 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData555 : TypedTerm cData547 cData4 :=
  (.fst cData554)

def cData556 : TypedTerm cData547 cData4 :=
  (.star cData555)

def cData557 : TypedTerm cData547 cData4 :=
  (.mul cData553 cData556)

def cData558 : TypedTerm cData547 cData4 :=
  (.star cData553)

def cData559 : TypedTerm cData547 cData4 :=
  (.mul cData555 cData558)

def cData560 : TypedTerm cData547 cData4 :=
  (.neg cData559)

def cData561 : TypedTerm cData547 cData4 :=
  (.add cData557 cData560)

def cData562 : TypedTerm cData547 cData4 :=
  (.snd cData552)

def cData563 : TypedTerm cData547 cData4 :=
  (.snd cData554)

def cData564 : TypedTerm cData547 cData4 :=
  (.star cData563)

def cData565 : TypedTerm cData547 cData4 :=
  (.mul cData562 cData564)

def cData566 : TypedTerm cData547 cData4 :=
  (.star cData562)

def cData567 : TypedTerm cData547 cData4 :=
  (.mul cData563 cData566)

def cData568 : TypedTerm cData547 cData4 :=
  (.neg cData567)

def cData569 : TypedTerm cData547 cData4 :=
  (.add cData565 cData568)

def cData570 : TypedTerm cData547 cData4 :=
  (.add cData561 cData569)

def cData571 : TypedTerm cData547 cData4 :=
  (.add cData561 cData570)

def cData572 : TypedTerm cData547 cData5 :=
  (.bound (.succ .zero))

def cData573 : TypedTerm cData547 cData4 :=
  (.fst cData572)

def cData574 : TypedTerm cData547 cData4 :=
  (.mul cData571 cData573)

def cData575 : TypedTerm cData547 cData4 :=
  (.mul cData553 cData564)

def cData576 : TypedTerm cData547 cData4 :=
  (.mul cData555 cData566)

def cData577 : TypedTerm cData547 cData4 :=
  (.neg cData576)

def cData578 : TypedTerm cData547 cData4 :=
  (.add cData575 cData577)

def cData579 : TypedTerm cData547 cData4 :=
  (.snd cData572)

def cData580 : TypedTerm cData547 cData4 :=
  (.mul cData578 cData579)

def cData581 : TypedTerm cData547 cData4 :=
  (.add cData574 cData580)

def cData582 : TypedTerm cData547 cData4 :=
  (.mul cData562 cData556)

def cData583 : TypedTerm cData547 cData4 :=
  (.mul cData563 cData558)

def cData584 : TypedTerm cData547 cData4 :=
  (.neg cData583)

def cData585 : TypedTerm cData547 cData4 :=
  (.add cData582 cData584)

def cData586 : TypedTerm cData547 cData4 :=
  (.mul cData585 cData573)

def cData587 : TypedTerm cData547 cData4 :=
  (.add cData569 cData570)

def cData588 : TypedTerm cData547 cData4 :=
  (.mul cData587 cData579)

def cData589 : TypedTerm cData547 cData4 :=
  (.add cData586 cData588)

def cData590 : TypedTerm cData547 cData5 :=
  (.pair cData581 cData589)

def cData591 : TypedTerm cData547 cData6 :=
  (.app cData549 cData590)

def cData592 : TypedTerm cData547 cData5 :=
  (.bound .zero)

def cData593 : TypedTerm cData547 cData4 :=
  (.fst cData592)

def cData594 : TypedTerm cData547 cData4 :=
  (.mul cData571 cData593)

def cData595 : TypedTerm cData547 cData4 :=
  (.snd cData592)

def cData596 : TypedTerm cData547 cData4 :=
  (.mul cData578 cData595)

def cData597 : TypedTerm cData547 cData4 :=
  (.add cData594 cData596)

def cData598 : TypedTerm cData547 cData4 :=
  (.mul cData585 cData593)

def cData599 : TypedTerm cData547 cData4 :=
  (.mul cData587 cData595)

def cData600 : TypedTerm cData547 cData4 :=
  (.add cData598 cData599)

def cData601 : TypedTerm cData547 cData5 :=
  (.pair cData597 cData600)

def cData602 : TypedTerm cData547 cData4 :=
  (.app cData591 cData601)

def cData603 : TypedTerm cData478 cData6 :=
  (.lam cData602)

def cData604 : TypedTerm cData477 cData7 :=
  (.lam cData603)

def cData605 : TypedFormula cData477 :=
  (.eq cData546 cData604)

def cData606 : TypedTerm cData477 cData12 :=
  (.snd cData545)

def cData607 : TypedTerm cData477 cData7 :=
  (.fst cData606)

def cData608 : TypedFormula cData477 :=
  (.eq cData607 cData546)

def cData609 : TypedTerm cData477 cData11 :=
  (.snd cData606)

def cData610 : TypedTerm cData477 cData4 :=
  (.fst cData609)

def cData611 : TypedFormula cData477 :=
  (.eq cData610 cData542)

def cData612 : TypedTerm cData477 cData10 :=
  (.snd cData609)

def cData613 : TypedTerm cData477 cData5 :=
  (.fst cData612)

def cData614 : TypedTerm cData477 cData4 :=
  (.star cData529)

def cData615 : TypedTerm cData477 cData4 :=
  (.mul cData526 cData614)

def cData616 : TypedTerm cData477 cData4 :=
  (.mul cData529 cData527)

def cData617 : TypedTerm cData477 cData4 :=
  (.neg cData616)

def cData618 : TypedTerm cData477 cData4 :=
  (.add cData615 cData617)

def cData619 : TypedTerm cData477 cData4 :=
  (.star cData533)

def cData620 : TypedTerm cData477 cData4 :=
  (.mul cData531 cData619)

def cData621 : TypedTerm cData477 cData4 :=
  (.mul cData533 cData532)

def cData622 : TypedTerm cData477 cData4 :=
  (.neg cData621)

def cData623 : TypedTerm cData477 cData4 :=
  (.add cData620 cData622)

def cData624 : TypedTerm cData477 cData4 :=
  (.add cData618 cData623)

def cData625 : TypedTerm cData477 cData4 :=
  (.add cData618 cData624)

def cData626 : TypedTerm cData477 cData4 :=
  (.mul cData625 cData526)

def cData627 : TypedTerm cData477 cData4 :=
  (.mul cData526 cData619)

def cData628 : TypedTerm cData477 cData4 :=
  (.mul cData529 cData532)

def cData629 : TypedTerm cData477 cData4 :=
  (.neg cData628)

def cData630 : TypedTerm cData477 cData4 :=
  (.add cData627 cData629)

def cData631 : TypedTerm cData477 cData4 :=
  (.mul cData630 cData531)

def cData632 : TypedTerm cData477 cData4 :=
  (.add cData626 cData631)

def cData633 : TypedTerm cData477 cData4 :=
  (.mul cData531 cData614)

def cData634 : TypedTerm cData477 cData4 :=
  (.mul cData533 cData527)

def cData635 : TypedTerm cData477 cData4 :=
  (.neg cData634)

def cData636 : TypedTerm cData477 cData4 :=
  (.add cData633 cData635)

def cData637 : TypedTerm cData477 cData4 :=
  (.mul cData636 cData526)

def cData638 : TypedTerm cData477 cData4 :=
  (.add cData623 cData624)

def cData639 : TypedTerm cData477 cData4 :=
  (.mul cData638 cData531)

def cData640 : TypedTerm cData477 cData4 :=
  (.add cData637 cData639)

def cData641 : TypedTerm cData477 cData5 :=
  (.pair cData632 cData640)

def cData642 : TypedFormula cData477 :=
  (.eq cData613 cData641)

def cData643 : List Ty :=
  [cData8, cData5, cData105, cData105, cData12, cData2]

def cData644 : List Ty :=
  [cData16, cData8, cData5, cData105, cData105, cData12, cData2]

def cData645 : TypedTerm cData644 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData646 : TypedTerm cData644 cData11 :=
  (.snd cData645)

def cData647 : TypedTerm cData644 cData10 :=
  (.snd cData646)

def cData648 : TypedTerm cData644 cData9 :=
  (.snd cData647)

def cData649 : TypedTerm cData644 cData8 :=
  (.bound (.succ .zero))

def cData650 : TypedTerm cData644 cData6 :=
  (.app cData648 cData649)

def cData651 : List Ty :=
  [cData5, cData16, cData8, cData5, cData105, cData105, cData12, cData2]

def cData652 : TypedTerm cData651 cData16 :=
  (.bound (.succ .zero))

def cData653 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData105, cData105, cData12, cData2]

def cData654 : TypedTerm cData653 cData15 :=
  (.bound .zero)

def cData655 : TypedTerm cData653 cData4 :=
  (.fst cData654)

def cData656 : TypedTerm cData653 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData657 : TypedTerm cData653 cData4 :=
  .one

def cData658 : TypedTerm cData653 cData5 :=
  (.bound (.succ .zero))

def cData659 : TypedTerm cData653 cData4 :=
  (.fst cData658)

def cData660 : TypedTerm cData653 cData5 :=
  (.snd cData654)

def cData661 : TypedTerm cData653 cData4 :=
  (.fst cData660)

def cData662 : TypedTerm cData653 cData4 :=
  (.star cData661)

def cData663 : TypedTerm cData653 cData4 :=
  (.mul cData659 cData662)

def cData664 : TypedTerm cData653 cData4 :=
  (.snd cData658)

def cData665 : TypedTerm cData653 cData4 :=
  (.snd cData660)

def cData666 : TypedTerm cData653 cData4 :=
  (.star cData665)

def cData667 : TypedTerm cData653 cData4 :=
  (.mul cData664 cData666)

def cData668 : TypedTerm cData653 cData4 :=
  (.add cData663 cData667)

def cData669 : TypedTerm cData653 cData4 :=
  (.add cData657 cData668)

def cData670 : TypedTerm cData653 cData4 :=
  (.mul cData669 cData669)

def cData671 : TypedTerm cData653 cData4 :=
  (.mul cData670 cData669)

def cData672 : TypedTerm cData653 cData4 :=
  (.neg cData668)

def cData673 : TypedTerm cData653 cData4 :=
  (.add cData657 cData672)

def cData674 : TypedTerm cData653 cData4 :=
  (.mul cData673 cData673)

def cData675 : TypedTerm cData653 cData4 :=
  (.mul cData674 cData673)

def cData676 : TypedTerm cData653 cData4 :=
  (.inv cData675)

def cData677 : TypedTerm cData653 cData4 :=
  (.ite cData656 cData671 cData676)

def cData678 : TypedTerm cData653 cData4 :=
  (.mul cData655 cData677)

def cData679 : TypedTerm cData651 cData4 :=
  (.sum cData652 cData678)

def cData680 : TypedTerm cData644 cData6 :=
  (.lam cData679)

def cData681 : TypedFormula cData644 :=
  (.eq cData650 cData680)

def cData682 : TypedTerm cData644 cData105 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData683 : TypedTerm cData644 cData12 :=
  (.snd cData682)

def cData684 : TypedTerm cData644 cData11 :=
  (.snd cData683)

def cData685 : TypedTerm cData644 cData10 :=
  (.snd cData684)

def cData686 : TypedTerm cData644 cData9 :=
  (.snd cData685)

def cData687 : TypedTerm cData644 cData6 :=
  (.app cData686 cData649)

def cData688 : TypedTerm cData653 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData689 : TypedTerm cData653 cData11 :=
  (.snd cData688)

def cData690 : TypedTerm cData653 cData10 :=
  (.snd cData689)

def cData691 : TypedTerm cData653 cData5 :=
  (.fst cData690)

def cData692 : TypedTerm cData653 cData4 :=
  (.fst cData691)

def cData693 : TypedTerm cData653 cData5 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData694 : TypedTerm cData653 cData4 :=
  (.fst cData693)

def cData695 : TypedTerm cData653 cData4 :=
  (.star cData694)

def cData696 : TypedTerm cData653 cData4 :=
  (.mul cData692 cData695)

def cData697 : TypedTerm cData653 cData4 :=
  (.star cData692)

def cData698 : TypedTerm cData653 cData4 :=
  (.mul cData694 cData697)

def cData699 : TypedTerm cData653 cData4 :=
  (.neg cData698)

def cData700 : TypedTerm cData653 cData4 :=
  (.add cData696 cData699)

def cData701 : TypedTerm cData653 cData4 :=
  (.snd cData691)

def cData702 : TypedTerm cData653 cData4 :=
  (.snd cData693)

def cData703 : TypedTerm cData653 cData4 :=
  (.star cData702)

def cData704 : TypedTerm cData653 cData4 :=
  (.mul cData701 cData703)

def cData705 : TypedTerm cData653 cData4 :=
  (.star cData701)

def cData706 : TypedTerm cData653 cData4 :=
  (.mul cData702 cData705)

def cData707 : TypedTerm cData653 cData4 :=
  (.neg cData706)

def cData708 : TypedTerm cData653 cData4 :=
  (.add cData704 cData707)

def cData709 : TypedTerm cData653 cData4 :=
  (.add cData700 cData708)

def cData710 : TypedTerm cData653 cData4 :=
  (.add cData700 cData709)

def cData711 : TypedTerm cData653 cData4 :=
  (.mul cData710 cData661)

def cData712 : TypedTerm cData653 cData4 :=
  (.mul cData692 cData703)

def cData713 : TypedTerm cData653 cData4 :=
  (.mul cData694 cData705)

def cData714 : TypedTerm cData653 cData4 :=
  (.neg cData713)

def cData715 : TypedTerm cData653 cData4 :=
  (.add cData712 cData714)

def cData716 : TypedTerm cData653 cData4 :=
  (.mul cData715 cData665)

def cData717 : TypedTerm cData653 cData4 :=
  (.add cData711 cData716)

def cData718 : TypedTerm cData653 cData4 :=
  (.mul cData701 cData695)

def cData719 : TypedTerm cData653 cData4 :=
  (.mul cData702 cData697)

def cData720 : TypedTerm cData653 cData4 :=
  (.neg cData719)

def cData721 : TypedTerm cData653 cData4 :=
  (.add cData718 cData720)

def cData722 : TypedTerm cData653 cData4 :=
  (.mul cData721 cData661)

def cData723 : TypedTerm cData653 cData4 :=
  (.add cData708 cData709)

def cData724 : TypedTerm cData653 cData4 :=
  (.mul cData723 cData665)

def cData725 : TypedTerm cData653 cData4 :=
  (.add cData722 cData724)

def cData726 : TypedTerm cData653 cData5 :=
  (.pair cData717 cData725)

def cData727 : TypedTerm cData653 cData4 :=
  (.fst cData726)

def cData728 : TypedTerm cData653 cData4 :=
  (.star cData727)

def cData729 : TypedTerm cData653 cData4 :=
  (.mul cData659 cData728)

def cData730 : TypedTerm cData653 cData4 :=
  (.snd cData726)

def cData731 : TypedTerm cData653 cData4 :=
  (.star cData730)

def cData732 : TypedTerm cData653 cData4 :=
  (.mul cData664 cData731)

def cData733 : TypedTerm cData653 cData4 :=
  (.add cData729 cData732)

def cData734 : TypedTerm cData653 cData4 :=
  (.add cData657 cData733)

def cData735 : TypedTerm cData653 cData4 :=
  (.mul cData734 cData734)

def cData736 : TypedTerm cData653 cData4 :=
  (.mul cData735 cData734)

def cData737 : TypedTerm cData653 cData4 :=
  (.neg cData733)

def cData738 : TypedTerm cData653 cData4 :=
  (.add cData657 cData737)

def cData739 : TypedTerm cData653 cData4 :=
  (.mul cData738 cData738)

def cData740 : TypedTerm cData653 cData4 :=
  (.mul cData739 cData738)

def cData741 : TypedTerm cData653 cData4 :=
  (.inv cData740)

def cData742 : TypedTerm cData653 cData4 :=
  (.ite cData656 cData736 cData741)

def cData743 : TypedTerm cData653 cData4 :=
  (.mul cData655 cData742)

def cData744 : TypedTerm cData651 cData4 :=
  (.sum cData652 cData743)

def cData745 : TypedTerm cData644 cData6 :=
  (.lam cData744)

def cData746 : TypedFormula cData644 :=
  (.eq cData687 cData745)

def cData747 : TypedFormula cData644 :=
  (.imp cData681 cData746)

def cData748 : TypedFormula cData643 :=
  (.all cData16 cData747)

def cData749 : TypedFormula cData477 :=
  (.all cData8 cData748)

def cData750 : TypedFormula cData477 :=
  (.conj cData642 cData749)

def cData751 : TypedFormula cData477 :=
  (.conj cData611 cData750)

def cData752 : TypedFormula cData477 :=
  (.conj cData608 cData751)

def cData753 : TypedFormula cData477 :=
  (.conj cData605 cData752)

def cData754 : TypedFormula cData477 :=
  (.conj cData544 cData753)

def cData755 : TypedFormula cData432 :=
  (.ex cData5 cData754)

def cData756 : TypedFormula cData432 :=
  (.conj cData521 cData755)

def cData757 : TypedFormula cData432 :=
  (.conj cData474 cData756)

def cData758 : TypedTerm cData432 cData105 :=
  (.bound .zero)

def cData759 : TypedTerm cData432 cData105 :=
  (.bound (.succ .zero))

def cData760 : TypedFormula cData432 :=
  (.eq cData758 cData759)

def cData761 : TypedFormula cData432 :=
  (.imp cData757 cData760)

def cData762 : TypedFormula cData106 :=
  (.all cData105 cData761)

def cData763 : TypedFormula cData106 :=
  (.conj cData431 cData762)

def cData764 : TypedFormula cData13 :=
  (.ex cData105 cData763)

def cData765 : TypedFormula cData13 :=
  (.imp cData104 cData764)

def cData766 : TypedFormula cData3 :=
  (.all cData12 cData765)

def cData767 : TypedFormula cData0 :=
  (.all cData2 cData766)

def cData768 : List (TypedFormula cData3) :=
  []

def cData769 : List (TypedFormula cData13) :=
  []

def cData770 : List (TypedFormula cData13) :=
  [cData104]

def cData771 : TypedTerm cData59 cData12 :=
  (.bound (.succ .zero))

def cData772 : TypedTerm cData59 cData11 :=
  (.snd cData771)

def cData773 : TypedTerm cData59 cData10 :=
  (.snd cData772)

def cData774 : TypedTerm cData59 cData5 :=
  (.fst cData773)

def cData775 : TypedTerm cData59 cData4 :=
  (.fst cData774)

def cData776 : TypedTerm cData59 cData4 :=
  (.star cData775)

def cData777 : TypedTerm cData59 cData5 :=
  (.bound .zero)

def cData778 : TypedTerm cData59 cData4 :=
  (.fst cData777)

def cData779 : TypedTerm cData59 cData4 :=
  (.mul cData776 cData778)

def cData780 : TypedTerm cData59 cData4 :=
  (.snd cData774)

def cData781 : TypedTerm cData59 cData4 :=
  (.star cData780)

def cData782 : TypedTerm cData59 cData4 :=
  (.snd cData777)

def cData783 : TypedTerm cData59 cData4 :=
  (.mul cData781 cData782)

def cData784 : TypedTerm cData59 cData4 :=
  (.add cData779 cData783)

def cData785 : TypedTerm cData59 cData4 :=
  .zero

def cData786 : TypedFormula cData59 :=
  (.eq cData784 cData785)

def cData787 : TypedTerm cData59 cData4 :=
  (.mul cData775 cData782)

def cData788 : TypedTerm cData59 cData4 :=
  (.mul cData780 cData778)

def cData789 : TypedTerm cData59 cData4 :=
  (.neg cData788)

def cData790 : TypedTerm cData59 cData4 :=
  (.add cData787 cData789)

def cData791 : TypedTerm cData59 cData4 :=
  (.fst cData772)

def cData792 : TypedFormula cData59 :=
  (.eq cData790 cData791)

def cData793 : TypedFormula cData59 :=
  (.conj cData786 cData792)

def cData794 : TypedTerm cData60 cData12 :=
  (.bound (.succ (.succ .zero)))

def cData795 : TypedTerm cData60 cData11 :=
  (.snd cData794)

def cData796 : TypedTerm cData60 cData10 :=
  (.snd cData795)

def cData797 : TypedTerm cData60 cData5 :=
  (.fst cData796)

def cData798 : TypedTerm cData60 cData4 :=
  (.fst cData797)

def cData799 : TypedTerm cData60 cData4 :=
  (.star cData798)

def cData800 : TypedTerm cData60 cData4 :=
  (.mul cData799 cData66)

def cData801 : TypedTerm cData60 cData4 :=
  (.snd cData797)

def cData802 : TypedTerm cData60 cData4 :=
  (.star cData801)

def cData803 : TypedTerm cData60 cData4 :=
  (.mul cData802 cData70)

def cData804 : TypedTerm cData60 cData4 :=
  (.add cData800 cData803)

def cData805 : TypedTerm cData60 cData4 :=
  .zero

def cData806 : TypedFormula cData60 :=
  (.eq cData804 cData805)

def cData807 : TypedTerm cData60 cData4 :=
  (.mul cData798 cData70)

def cData808 : TypedTerm cData60 cData4 :=
  (.mul cData801 cData66)

def cData809 : TypedTerm cData60 cData4 :=
  (.neg cData808)

def cData810 : TypedTerm cData60 cData4 :=
  (.add cData807 cData809)

def cData811 : TypedTerm cData60 cData4 :=
  (.fst cData795)

def cData812 : TypedFormula cData60 :=
  (.eq cData810 cData811)

def cData813 : TypedFormula cData60 :=
  (.conj cData806 cData812)

def cData814 : TypedFormula cData60 :=
  (.eq cData65 cData63)

def cData815 : TypedFormula cData60 :=
  (.imp cData813 cData814)

def cData816 : TypedFormula cData59 :=
  (.all cData5 cData815)

def cData817 : TypedFormula cData59 :=
  (.conj cData793 cData816)

def cData818 : TypedFormula cData13 :=
  (.ex cData5 cData817)

def cData819 : TypedFormula cData13 :=
  (.imp cData101 cData818)

def cData820 : List Ty :=
  [cData4, cData12, cData2]

def cData821 : TypedTerm cData820 cData12 :=
  (.bound (.succ .zero))

def cData822 : TypedTerm cData820 cData11 :=
  (.snd cData821)

def cData823 : TypedTerm cData820 cData10 :=
  (.snd cData822)

def cData824 : TypedTerm cData820 cData5 :=
  (.fst cData823)

def cData825 : TypedTerm cData820 cData4 :=
  (.fst cData824)

def cData826 : TypedTerm cData820 cData4 :=
  (.star cData825)

def cData827 : TypedTerm cData820 cData4 :=
  (.mul cData826 cData825)

def cData828 : TypedTerm cData820 cData4 :=
  (.snd cData824)

def cData829 : TypedTerm cData820 cData4 :=
  (.star cData828)

def cData830 : TypedTerm cData820 cData4 :=
  (.mul cData829 cData828)

def cData831 : TypedTerm cData820 cData4 :=
  (.add cData827 cData830)

def cData832 : TypedTerm cData820 cData4 :=
  .one

def cData833 : TypedFormula cData820 :=
  (.eq cData831 cData832)

def cData834 : List Ty :=
  [cData5, cData4, cData12, cData2]

def cData835 : TypedTerm cData834 cData12 :=
  (.bound (.succ (.succ .zero)))

def cData836 : TypedTerm cData834 cData11 :=
  (.snd cData835)

def cData837 : TypedTerm cData834 cData10 :=
  (.snd cData836)

def cData838 : TypedTerm cData834 cData5 :=
  (.fst cData837)

def cData839 : TypedTerm cData834 cData4 :=
  (.fst cData838)

def cData840 : TypedTerm cData834 cData4 :=
  (.star cData839)

def cData841 : TypedTerm cData834 cData5 :=
  (.bound .zero)

def cData842 : TypedTerm cData834 cData4 :=
  (.fst cData841)

def cData843 : TypedTerm cData834 cData4 :=
  (.mul cData840 cData842)

def cData844 : TypedTerm cData834 cData4 :=
  (.snd cData838)

def cData845 : TypedTerm cData834 cData4 :=
  (.star cData844)

def cData846 : TypedTerm cData834 cData4 :=
  (.snd cData841)

def cData847 : TypedTerm cData834 cData4 :=
  (.mul cData845 cData846)

def cData848 : TypedTerm cData834 cData4 :=
  (.add cData843 cData847)

def cData849 : TypedTerm cData834 cData4 :=
  .zero

def cData850 : TypedFormula cData834 :=
  (.eq cData848 cData849)

def cData851 : TypedTerm cData834 cData4 :=
  (.mul cData839 cData846)

def cData852 : TypedTerm cData834 cData4 :=
  (.mul cData844 cData842)

def cData853 : TypedTerm cData834 cData4 :=
  (.neg cData852)

def cData854 : TypedTerm cData834 cData4 :=
  (.add cData851 cData853)

def cData855 : TypedTerm cData834 cData4 :=
  (.bound (.succ .zero))

def cData856 : TypedFormula cData834 :=
  (.eq cData854 cData855)

def cData857 : TypedFormula cData834 :=
  (.conj cData850 cData856)

def cData858 : List Ty :=
  [cData5, cData5, cData4, cData12, cData2]

def cData859 : TypedTerm cData858 cData12 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData860 : TypedTerm cData858 cData11 :=
  (.snd cData859)

def cData861 : TypedTerm cData858 cData10 :=
  (.snd cData860)

def cData862 : TypedTerm cData858 cData5 :=
  (.fst cData861)

def cData863 : TypedTerm cData858 cData4 :=
  (.fst cData862)

def cData864 : TypedTerm cData858 cData4 :=
  (.star cData863)

def cData865 : TypedTerm cData858 cData5 :=
  (.bound .zero)

def cData866 : TypedTerm cData858 cData4 :=
  (.fst cData865)

def cData867 : TypedTerm cData858 cData4 :=
  (.mul cData864 cData866)

def cData868 : TypedTerm cData858 cData4 :=
  (.snd cData862)

def cData869 : TypedTerm cData858 cData4 :=
  (.star cData868)

def cData870 : TypedTerm cData858 cData4 :=
  (.snd cData865)

def cData871 : TypedTerm cData858 cData4 :=
  (.mul cData869 cData870)

def cData872 : TypedTerm cData858 cData4 :=
  (.add cData867 cData871)

def cData873 : TypedTerm cData858 cData4 :=
  .zero

def cData874 : TypedFormula cData858 :=
  (.eq cData872 cData873)

def cData875 : TypedTerm cData858 cData4 :=
  (.mul cData863 cData870)

def cData876 : TypedTerm cData858 cData4 :=
  (.mul cData868 cData866)

def cData877 : TypedTerm cData858 cData4 :=
  (.neg cData876)

def cData878 : TypedTerm cData858 cData4 :=
  (.add cData875 cData877)

def cData879 : TypedTerm cData858 cData4 :=
  (.bound (.succ (.succ .zero)))

def cData880 : TypedFormula cData858 :=
  (.eq cData878 cData879)

def cData881 : TypedFormula cData858 :=
  (.conj cData874 cData880)

def cData882 : TypedTerm cData858 cData5 :=
  (.bound (.succ .zero))

def cData883 : TypedFormula cData858 :=
  (.eq cData865 cData882)

def cData884 : TypedFormula cData858 :=
  (.imp cData881 cData883)

def cData885 : TypedFormula cData834 :=
  (.all cData5 cData884)

def cData886 : TypedFormula cData834 :=
  (.conj cData857 cData885)

def cData887 : TypedFormula cData820 :=
  (.ex cData5 cData886)

def cData888 : TypedFormula cData820 :=
  (.imp cData833 cData887)

def cData889 : TypedFormula cData13 :=
  (.all cData4 cData888)

def cData890 : List Ty :=
  [cData4, cData5, cData12, cData2]

def cData891 : TypedTerm cData890 cData5 :=
  (.bound (.succ .zero))

def cData892 : TypedTerm cData890 cData4 :=
  (.fst cData891)

def cData893 : TypedTerm cData890 cData4 :=
  (.star cData892)

def cData894 : TypedTerm cData890 cData4 :=
  (.mul cData893 cData892)

def cData895 : TypedTerm cData890 cData4 :=
  (.snd cData891)

def cData896 : TypedTerm cData890 cData4 :=
  (.star cData895)

def cData897 : TypedTerm cData890 cData4 :=
  (.mul cData896 cData895)

def cData898 : TypedTerm cData890 cData4 :=
  (.add cData894 cData897)

def cData899 : TypedTerm cData890 cData4 :=
  .one

def cData900 : TypedFormula cData890 :=
  (.eq cData898 cData899)

def cData901 : List Ty :=
  [cData5, cData4, cData5, cData12, cData2]

def cData902 : TypedTerm cData901 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData903 : TypedTerm cData901 cData4 :=
  (.fst cData902)

def cData904 : TypedTerm cData901 cData4 :=
  (.star cData903)

def cData905 : TypedTerm cData901 cData5 :=
  (.bound .zero)

def cData906 : TypedTerm cData901 cData4 :=
  (.fst cData905)

def cData907 : TypedTerm cData901 cData4 :=
  (.mul cData904 cData906)

def cData908 : TypedTerm cData901 cData4 :=
  (.snd cData902)

def cData909 : TypedTerm cData901 cData4 :=
  (.star cData908)

def cData910 : TypedTerm cData901 cData4 :=
  (.snd cData905)

def cData911 : TypedTerm cData901 cData4 :=
  (.mul cData909 cData910)

def cData912 : TypedTerm cData901 cData4 :=
  (.add cData907 cData911)

def cData913 : TypedTerm cData901 cData4 :=
  .zero

def cData914 : TypedFormula cData901 :=
  (.eq cData912 cData913)

def cData915 : TypedTerm cData901 cData4 :=
  (.mul cData903 cData910)

def cData916 : TypedTerm cData901 cData4 :=
  (.mul cData908 cData906)

def cData917 : TypedTerm cData901 cData4 :=
  (.neg cData916)

def cData918 : TypedTerm cData901 cData4 :=
  (.add cData915 cData917)

def cData919 : TypedTerm cData901 cData4 :=
  (.bound (.succ .zero))

def cData920 : TypedFormula cData901 :=
  (.eq cData918 cData919)

def cData921 : TypedFormula cData901 :=
  (.conj cData914 cData920)

def cData922 : List Ty :=
  [cData5, cData5, cData4, cData5, cData12, cData2]

def cData923 : TypedTerm cData922 cData5 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData924 : TypedTerm cData922 cData4 :=
  (.fst cData923)

def cData925 : TypedTerm cData922 cData4 :=
  (.star cData924)

def cData926 : TypedTerm cData922 cData5 :=
  (.bound .zero)

def cData927 : TypedTerm cData922 cData4 :=
  (.fst cData926)

def cData928 : TypedTerm cData922 cData4 :=
  (.mul cData925 cData927)

def cData929 : TypedTerm cData922 cData4 :=
  (.snd cData923)

def cData930 : TypedTerm cData922 cData4 :=
  (.star cData929)

def cData931 : TypedTerm cData922 cData4 :=
  (.snd cData926)

def cData932 : TypedTerm cData922 cData4 :=
  (.mul cData930 cData931)

def cData933 : TypedTerm cData922 cData4 :=
  (.add cData928 cData932)

def cData934 : TypedTerm cData922 cData4 :=
  .zero

def cData935 : TypedFormula cData922 :=
  (.eq cData933 cData934)

def cData936 : TypedTerm cData922 cData4 :=
  (.mul cData924 cData931)

def cData937 : TypedTerm cData922 cData4 :=
  (.mul cData929 cData927)

def cData938 : TypedTerm cData922 cData4 :=
  (.neg cData937)

def cData939 : TypedTerm cData922 cData4 :=
  (.add cData936 cData938)

def cData940 : TypedTerm cData922 cData4 :=
  (.bound (.succ (.succ .zero)))

def cData941 : TypedFormula cData922 :=
  (.eq cData939 cData940)

def cData942 : TypedFormula cData922 :=
  (.conj cData935 cData941)

def cData943 : TypedTerm cData922 cData5 :=
  (.bound (.succ .zero))

def cData944 : TypedFormula cData922 :=
  (.eq cData926 cData943)

def cData945 : TypedFormula cData922 :=
  (.imp cData942 cData944)

def cData946 : TypedFormula cData901 :=
  (.all cData5 cData945)

def cData947 : TypedFormula cData901 :=
  (.conj cData921 cData946)

def cData948 : TypedFormula cData890 :=
  (.ex cData5 cData947)

def cData949 : TypedFormula cData890 :=
  (.imp cData900 cData948)

def cData950 : TypedFormula cData59 :=
  (.all cData4 cData949)

def cData951 : TypedFormula cData13 :=
  (.all cData5 cData950)

def cData952 : List Ty :=
  [cData8, cData5, cData12, cData2]

def cData953 : List Ty :=
  [cData16, cData8, cData5, cData12, cData2]

def cData954 : TypedTerm cData953 cData12 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData955 : TypedTerm cData953 cData11 :=
  (.snd cData954)

def cData956 : TypedTerm cData953 cData10 :=
  (.snd cData955)

def cData957 : TypedTerm cData953 cData9 :=
  (.snd cData956)

def cData958 : TypedTerm cData953 cData8 :=
  (.bound (.succ .zero))

def cData959 : TypedTerm cData953 cData6 :=
  (.app cData957 cData958)

def cData960 : List Ty :=
  [cData5, cData16, cData8, cData5, cData12, cData2]

def cData961 : TypedTerm cData960 cData16 :=
  (.bound (.succ .zero))

def cData962 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData12, cData2]

def cData963 : TypedTerm cData962 cData15 :=
  (.bound .zero)

def cData964 : TypedTerm cData962 cData4 :=
  (.fst cData963)

def cData965 : TypedTerm cData962 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData966 : TypedTerm cData962 cData4 :=
  .one

def cData967 : TypedTerm cData962 cData5 :=
  (.bound (.succ .zero))

def cData968 : TypedTerm cData962 cData4 :=
  (.fst cData967)

def cData969 : TypedTerm cData962 cData5 :=
  (.snd cData963)

def cData970 : TypedTerm cData962 cData4 :=
  (.fst cData969)

def cData971 : TypedTerm cData962 cData4 :=
  (.star cData970)

def cData972 : TypedTerm cData962 cData4 :=
  (.mul cData968 cData971)

def cData973 : TypedTerm cData962 cData4 :=
  (.snd cData967)

def cData974 : TypedTerm cData962 cData4 :=
  (.snd cData969)

def cData975 : TypedTerm cData962 cData4 :=
  (.star cData974)

def cData976 : TypedTerm cData962 cData4 :=
  (.mul cData973 cData975)

def cData977 : TypedTerm cData962 cData4 :=
  (.add cData972 cData976)

def cData978 : TypedTerm cData962 cData4 :=
  (.add cData966 cData977)

def cData979 : TypedTerm cData962 cData4 :=
  (.mul cData978 cData978)

def cData980 : TypedTerm cData962 cData4 :=
  (.mul cData979 cData978)

def cData981 : TypedTerm cData962 cData4 :=
  (.neg cData977)

def cData982 : TypedTerm cData962 cData4 :=
  (.add cData966 cData981)

def cData983 : TypedTerm cData962 cData4 :=
  (.mul cData982 cData982)

def cData984 : TypedTerm cData962 cData4 :=
  (.mul cData983 cData982)

def cData985 : TypedTerm cData962 cData4 :=
  (.inv cData984)

def cData986 : TypedTerm cData962 cData4 :=
  (.ite cData965 cData980 cData985)

def cData987 : TypedTerm cData962 cData4 :=
  (.mul cData964 cData986)

def cData988 : TypedTerm cData960 cData4 :=
  (.sum cData961 cData987)

def cData989 : TypedTerm cData953 cData6 :=
  (.lam cData988)

def cData990 : TypedFormula cData953 :=
  (.eq cData959 cData989)

def cData991 : TypedFormula cData952 :=
  (.ex cData16 cData990)

def cData992 : TypedFormula cData59 :=
  (.all cData8 cData991)

def cData993 : TypedTerm cData59 cData7 :=
  (.fst cData771)

def cData994 : List Ty :=
  [cData5, cData5, cData5, cData12, cData2]

def cData995 : TypedTerm cData994 cData2 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData996 : TypedTerm cData994 cData4 :=
  .one

def cData997 : TypedTerm cData994 cData5 :=
  (.bound (.succ .zero))

def cData998 : TypedTerm cData994 cData4 :=
  (.fst cData997)

def cData999 : TypedTerm cData994 cData5 :=
  (.bound .zero)

def cData1000 : TypedTerm cData994 cData4 :=
  (.fst cData999)

def cData1001 : TypedTerm cData994 cData4 :=
  (.star cData1000)

def cData1002 : TypedTerm cData994 cData4 :=
  (.mul cData998 cData1001)

def cData1003 : TypedTerm cData994 cData4 :=
  (.snd cData997)

def cData1004 : TypedTerm cData994 cData4 :=
  (.snd cData999)

def cData1005 : TypedTerm cData994 cData4 :=
  (.star cData1004)

def cData1006 : TypedTerm cData994 cData4 :=
  (.mul cData1003 cData1005)

def cData1007 : TypedTerm cData994 cData4 :=
  (.add cData1002 cData1006)

def cData1008 : TypedTerm cData994 cData4 :=
  (.add cData996 cData1007)

def cData1009 : TypedTerm cData994 cData4 :=
  (.mul cData1008 cData1008)

def cData1010 : TypedTerm cData994 cData4 :=
  (.mul cData1009 cData1008)

def cData1011 : TypedTerm cData994 cData4 :=
  (.neg cData1007)

def cData1012 : TypedTerm cData994 cData4 :=
  (.add cData996 cData1011)

def cData1013 : TypedTerm cData994 cData4 :=
  (.mul cData1012 cData1012)

def cData1014 : TypedTerm cData994 cData4 :=
  (.mul cData1013 cData1012)

def cData1015 : TypedTerm cData994 cData4 :=
  (.inv cData1014)

def cData1016 : TypedTerm cData994 cData4 :=
  (.ite cData995 cData1010 cData1015)

def cData1017 : TypedTerm cData60 cData6 :=
  (.lam cData1016)

def cData1018 : TypedTerm cData59 cData7 :=
  (.lam cData1017)

def cData1019 : TypedFormula cData59 :=
  (.eq cData993 cData1018)

def cData1020 : TypedTerm cData59 cData4 :=
  (.star cData791)

def cData1021 : TypedTerm cData59 cData4 :=
  (.mul cData1020 cData791)

def cData1022 : TypedTerm cData59 cData4 :=
  .one

def cData1023 : TypedFormula cData59 :=
  (.eq cData1021 cData1022)

def cData1024 : TypedTerm cData59 cData4 :=
  (.mul cData776 cData775)

def cData1025 : TypedTerm cData59 cData4 :=
  (.mul cData781 cData780)

def cData1026 : TypedTerm cData59 cData4 :=
  (.add cData1024 cData1025)

def cData1027 : TypedFormula cData59 :=
  (.eq cData1026 cData1022)

def cData1028 : TypedFormula cData59 :=
  (.conj cData1023 cData1027)

def cData1029 : TypedFormula cData59 :=
  (.conj cData1019 cData1028)

def cData1030 : TypedFormula cData59 :=
  (.conj cData992 cData1029)

def cData1031 : List (TypedFormula cData59) :=
  [cData1030]

def cData1032 : List Ty :=
  [cData8, cData4, cData5, cData12, cData2]

def cData1033 : List Ty :=
  [cData16, cData8, cData4, cData5, cData12, cData2]

def cData1034 : TypedTerm cData1033 cData12 :=
  (.bound (.succ (.succ (.succ (.succ .zero)))))

def cData1035 : TypedTerm cData1033 cData11 :=
  (.snd cData1034)

def cData1036 : TypedTerm cData1033 cData10 :=
  (.snd cData1035)

def cData1037 : TypedTerm cData1033 cData9 :=
  (.snd cData1036)

def cData1038 : TypedTerm cData1033 cData8 :=
  (.bound (.succ .zero))

def cData1039 : TypedTerm cData1033 cData6 :=
  (.app cData1037 cData1038)

def cData1040 : List Ty :=
  [cData5, cData16, cData8, cData4, cData5, cData12, cData2]

def cData1041 : TypedTerm cData1040 cData16 :=
  (.bound (.succ .zero))

def cData1042 : List Ty :=
  [cData15, cData5, cData16, cData8, cData4, cData5, cData12, cData2]

def cData1043 : TypedTerm cData1042 cData15 :=
  (.bound .zero)

def cData1044 : TypedTerm cData1042 cData4 :=
  (.fst cData1043)

def cData1045 : TypedTerm cData1042 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

def cData1046 : TypedTerm cData1042 cData4 :=
  .one

def cData1047 : TypedTerm cData1042 cData5 :=
  (.bound (.succ .zero))

def cData1048 : TypedTerm cData1042 cData4 :=
  (.fst cData1047)

def cData1049 : TypedTerm cData1042 cData5 :=
  (.snd cData1043)

def cData1050 : TypedTerm cData1042 cData4 :=
  (.fst cData1049)

def cData1051 : TypedTerm cData1042 cData4 :=
  (.star cData1050)

def cData1052 : TypedTerm cData1042 cData4 :=
  (.mul cData1048 cData1051)

def cData1053 : TypedTerm cData1042 cData4 :=
  (.snd cData1047)

def cData1054 : TypedTerm cData1042 cData4 :=
  (.snd cData1049)

def cData1055 : TypedTerm cData1042 cData4 :=
  (.star cData1054)

def cData1056 : TypedTerm cData1042 cData4 :=
  (.mul cData1053 cData1055)

def cData1057 : TypedTerm cData1042 cData4 :=
  (.add cData1052 cData1056)

def cData1058 : TypedTerm cData1042 cData4 :=
  (.add cData1046 cData1057)

def cData1059 : TypedTerm cData1042 cData4 :=
  (.mul cData1058 cData1058)

def cData1060 : TypedTerm cData1042 cData4 :=
  (.mul cData1059 cData1058)

def cData1061 : TypedTerm cData1042 cData4 :=
  (.neg cData1057)

def cData1062 : TypedTerm cData1042 cData4 :=
  (.add cData1046 cData1061)

def cData1063 : TypedTerm cData1042 cData4 :=
  (.mul cData1062 cData1062)

def cData1064 : TypedTerm cData1042 cData4 :=
  (.mul cData1063 cData1062)

def cData1065 : TypedTerm cData1042 cData4 :=
  (.inv cData1064)

def cData1066 : TypedTerm cData1042 cData4 :=
  (.ite cData1045 cData1060 cData1065)

def cData1067 : TypedTerm cData1042 cData4 :=
  (.mul cData1044 cData1066)

def cData1068 : TypedTerm cData1040 cData4 :=
  (.sum cData1041 cData1067)

def cData1069 : TypedTerm cData1033 cData6 :=
  (.lam cData1068)

def cData1070 : TypedFormula cData1033 :=
  (.eq cData1039 cData1069)

def cData1071 : TypedFormula cData1032 :=
  (.ex cData16 cData1070)

def cData1072 : TypedFormula cData890 :=
  (.all cData8 cData1071)

def cData1073 : TypedTerm cData890 cData12 :=
  (.bound (.succ (.succ .zero)))

def cData1074 : TypedTerm cData890 cData7 :=
  (.fst cData1073)

def cData1075 : TypedTerm cData922 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData1076 : TypedTerm cData922 cData4 :=
  .one

def cData1077 : TypedTerm cData922 cData4 :=
  (.fst cData943)

def cData1078 : TypedTerm cData922 cData4 :=
  (.star cData927)

def cData1079 : TypedTerm cData922 cData4 :=
  (.mul cData1077 cData1078)

def cData1080 : TypedTerm cData922 cData4 :=
  (.snd cData943)

def cData1081 : TypedTerm cData922 cData4 :=
  (.star cData931)

def cData1082 : TypedTerm cData922 cData4 :=
  (.mul cData1080 cData1081)

def cData1083 : TypedTerm cData922 cData4 :=
  (.add cData1079 cData1082)

def cData1084 : TypedTerm cData922 cData4 :=
  (.add cData1076 cData1083)

def cData1085 : TypedTerm cData922 cData4 :=
  (.mul cData1084 cData1084)

def cData1086 : TypedTerm cData922 cData4 :=
  (.mul cData1085 cData1084)

def cData1087 : TypedTerm cData922 cData4 :=
  (.neg cData1083)

def cData1088 : TypedTerm cData922 cData4 :=
  (.add cData1076 cData1087)

def cData1089 : TypedTerm cData922 cData4 :=
  (.mul cData1088 cData1088)

def cData1090 : TypedTerm cData922 cData4 :=
  (.mul cData1089 cData1088)

def cData1091 : TypedTerm cData922 cData4 :=
  (.inv cData1090)

def cData1092 : TypedTerm cData922 cData4 :=
  (.ite cData1075 cData1086 cData1091)

def cData1093 : TypedTerm cData901 cData6 :=
  (.lam cData1092)

def cData1094 : TypedTerm cData890 cData7 :=
  (.lam cData1093)

def cData1095 : TypedFormula cData890 :=
  (.eq cData1074 cData1094)

def cData1096 : TypedTerm cData890 cData11 :=
  (.snd cData1073)

def cData1097 : TypedTerm cData890 cData4 :=
  (.fst cData1096)

def cData1098 : TypedTerm cData890 cData4 :=
  (.star cData1097)

def cData1099 : TypedTerm cData890 cData4 :=
  (.mul cData1098 cData1097)

def cData1100 : TypedFormula cData890 :=
  (.eq cData1099 cData899)

def cData1101 : TypedTerm cData890 cData10 :=
  (.snd cData1096)

def cData1102 : TypedTerm cData890 cData5 :=
  (.fst cData1101)

def cData1103 : TypedTerm cData890 cData4 :=
  (.fst cData1102)

def cData1104 : TypedTerm cData890 cData4 :=
  (.star cData1103)

def cData1105 : TypedTerm cData890 cData4 :=
  (.mul cData1104 cData1103)

def cData1106 : TypedTerm cData890 cData4 :=
  (.snd cData1102)

def cData1107 : TypedTerm cData890 cData4 :=
  (.star cData1106)

def cData1108 : TypedTerm cData890 cData4 :=
  (.mul cData1107 cData1106)

def cData1109 : TypedTerm cData890 cData4 :=
  (.add cData1105 cData1108)

def cData1110 : TypedFormula cData890 :=
  (.eq cData1109 cData899)

def cData1111 : TypedFormula cData890 :=
  (.conj cData1100 cData1110)

def cData1112 : TypedFormula cData890 :=
  (.conj cData1095 cData1111)

def cData1113 : TypedFormula cData890 :=
  (.conj cData1072 cData1112)

def cData1114 : List (TypedFormula cData890) :=
  [cData1113]

def cData1115 : List (TypedFormula cData890) :=
  [cData900, cData1113]

def cData1116 : TypedTerm cData890 cData4 :=
  (.bound .zero)

def cData1117 : TypedTerm cData890 cData4 :=
  (.mul cData1116 cData896)

def cData1118 : TypedTerm cData890 cData4 :=
  (.neg cData1117)

def cData1119 : TypedTerm cData890 cData4 :=
  (.mul cData1116 cData893)

def cData1120 : TypedTerm cData890 cData5 :=
  (.pair cData1118 cData1119)

def cData1121 : TypedTerm cData890 cData4 :=
  (.fst cData1120)

def cData1122 : TypedTerm cData890 cData4 :=
  (.mul cData893 cData1121)

def cData1123 : TypedTerm cData890 cData4 :=
  (.snd cData1120)

def cData1124 : TypedTerm cData890 cData4 :=
  (.mul cData896 cData1123)

def cData1125 : TypedTerm cData890 cData4 :=
  (.add cData1122 cData1124)

def cData1126 : TypedTerm cData890 cData4 :=
  .zero

def cData1127 : TypedFormula cData890 :=
  (.eq cData1125 cData1126)

def cData1128 : TypedTerm cData890 cData4 :=
  (.mul cData892 cData1123)

def cData1129 : TypedTerm cData890 cData4 :=
  (.mul cData895 cData1121)

def cData1130 : TypedTerm cData890 cData4 :=
  (.neg cData1129)

def cData1131 : TypedTerm cData890 cData4 :=
  (.add cData1128 cData1130)

def cData1132 : TypedFormula cData890 :=
  (.eq cData1131 cData1116)

def cData1133 : TypedFormula cData890 :=
  (.conj cData1127 cData1132)

def cData1134 : TypedTerm cData901 cData4 :=
  (.mul cData919 cData909)

def cData1135 : TypedTerm cData901 cData4 :=
  (.neg cData1134)

def cData1136 : TypedTerm cData901 cData4 :=
  (.mul cData919 cData904)

def cData1137 : TypedTerm cData901 cData5 :=
  (.pair cData1135 cData1136)

def cData1138 : TypedFormula cData901 :=
  (.eq cData905 cData1137)

def cData1139 : TypedFormula cData901 :=
  (.imp cData921 cData1138)

def cData1140 : TypedFormula cData890 :=
  (.all cData5 cData1139)

def cData1141 : TypedFormula cData890 :=
  (.conj cData1133 cData1140)

def cData1142 : TypedFormula cData890 :=
  (.eq cData1119 cData1123)

def cData1143 : TypedFormula cData890 :=
  (.eq cData1123 cData1119)

def cProof0 : P :=
  .sndPair

theorem cAccepted0 : checkTyped inferRule cData890 cData1115 cData1143 cProof0 = true :=
  by decide +kernel

def cProof1 : P :=
  (.eqSymm cProof0)

theorem cAccepted1 : checkTyped inferRule cData890 cData1115 cData1142 cProof1 = true :=
  (NativeJointStructuralComposition.eqSymm inferRule cData890 cData1115 cData1119 cData1123 cProof0 cAccepted0)

def cData1144 : TypedTerm cData890 cData4 :=
  (.mul cData896 cData1119)

def cData1145 : TypedTerm cData890 cData4 :=
  (.add cData1122 cData1144)

def cData1146 : TypedFormula cData890 :=
  (.eq cData1145 cData1126)

def cData1147 : TypedFormula cData890 :=
  (.eq cData1118 cData1121)

def cData1148 : TypedFormula cData890 :=
  (.eq cData1121 cData1118)

def cProof2 : P :=
  .fstPair

theorem cAccepted2 : checkTyped inferRule cData890 cData1115 cData1148 cProof2 = true :=
  by decide +kernel

def cProof3 : P :=
  (.eqSymm cProof2)

theorem cAccepted3 : checkTyped inferRule cData890 cData1115 cData1147 cProof3 = true :=
  (NativeJointStructuralComposition.eqSymm inferRule cData890 cData1115 cData1118 cData1121 cProof2 cAccepted2)

def cData1149 : TypedTerm cData890 cData4 :=
  (.mul cData893 cData1118)

def cData1150 : TypedTerm cData890 cData4 :=
  (.add cData1149 cData1144)

def cData1151 : TypedFormula cData890 :=
  (.eq cData1150 cData1126)

def cProof4 : P :=
  (.rule (.inl (.inl (Concise.NativeJointScalarReflectionCore.RuleCode.mk [(.fst (.bound 1)), (.snd (.bound 1)), (.bound 0)] [0] [] (.ideal (.add (.mul (.conj (.var 0)) (.neg (.mul (.var 2) (.conj (.var 1))))) (.mul (.conj (.var 1)) (.mul (.var 2) (.conj (.var 0))))) .zero [.zero]) (.add (.mul (.star (.fst (.bound 1))) (.neg (.mul (.bound 0) (.star (.snd (.bound 1)))))) (.mul (.star (.snd (.bound 1))) (.mul (.bound 0) (.star (.fst (.bound 1)))))) .zero))))

theorem cAccepted4 : checkTyped inferRule cData890 cData1115 cData1151 cProof4 = true :=
  by decide +kernel

def cData1152 : Formula :=
  (.eq (.add (.mul (.star (.fst (.bound 2))) (.bound 0)) (.mul (.star (.snd (.bound 2))) (.mul (.bound 1) (.star (.fst (.bound 2)))))) .zero)

def cData1153 : Term :=
  (.neg (.mul (.bound 0) (.star (.snd (.bound 1)))))

def cData1154 : Term :=
  (.fst (.pair (.neg (.mul (.bound 0) (.star (.snd (.bound 1))))) (.mul (.bound 0) (.star (.fst (.bound 1))))))

def cData1155 : List Ty :=
  [cData4, cData4, cData5, cData12, cData2]

def cData1156 : TypedTerm cData1155 cData5 :=
  (.bound (.succ (.succ .zero)))

def cData1157 : TypedTerm cData1155 cData4 :=
  (.fst cData1156)

def cData1158 : TypedTerm cData1155 cData4 :=
  (.star cData1157)

def cData1159 : TypedTerm cData1155 cData4 :=
  (.bound .zero)

def cData1160 : TypedTerm cData1155 cData4 :=
  (.mul cData1158 cData1159)

def cData1161 : TypedTerm cData1155 cData4 :=
  (.snd cData1156)

def cData1162 : TypedTerm cData1155 cData4 :=
  (.star cData1161)

def cData1163 : TypedTerm cData1155 cData4 :=
  (.bound (.succ .zero))

def cData1164 : TypedTerm cData1155 cData4 :=
  (.mul cData1163 cData1158)

def cData1165 : TypedTerm cData1155 cData4 :=
  (.mul cData1162 cData1164)

def cData1166 : TypedTerm cData1155 cData4 :=
  (.add cData1160 cData1165)

def cData1167 : TypedTerm cData1155 cData4 :=
  .zero

def cData1168 : TypedFormula cData1155 :=
  (.eq cData1166 cData1167)

def cData1169 : Σ a, TypedTerm cData890 a :=
  ⟨.scalar, cData1118⟩

def cData1170 : Σ a, TypedTerm cData890 a :=
  ⟨.scalar, cData1121⟩

def cProof5 : P :=
  (.eqSubst .scalar cData1152 cData1153 cData1154 cProof3 cProof4)

theorem cAccepted5 : checkTyped inferRule cData890 cData1115 cData1146 cProof5 = true :=
  (NativeJointStructuralComposition.eqSubst inferRule cData890 cData1115 .scalar cData1152 cData1153 cData1154 cData1146 cData1168 cData1169 cData1170 cData1118 cData1121 cProof3 cProof4 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) cAccepted3 cAccepted4 (by rfl))

def cData1171 : Formula :=
  (.eq (.add (.mul (.star (.fst (.bound 2))) (.fst (.pair (.neg (.mul (.bound 1) (.star (.snd (.bound 2))))) (.mul (.bound 1) (.star (.fst (.bound 2))))))) (.mul (.star (.snd (.bound 2))) (.bound 0))) .zero)

def cData1172 : Term :=
  (.mul (.bound 0) (.star (.fst (.bound 1))))

def cData1173 : Term :=
  (.snd (.pair (.neg (.mul (.bound 0) (.star (.snd (.bound 1))))) (.mul (.bound 0) (.star (.fst (.bound 1))))))

def cData1174 : TypedTerm cData1155 cData4 :=
  (.mul cData1163 cData1162)

def cData1175 : TypedTerm cData1155 cData4 :=
  (.neg cData1174)

def cData1176 : TypedTerm cData1155 cData5 :=
  (.pair cData1175 cData1164)

def cData1177 : TypedTerm cData1155 cData4 :=
  (.fst cData1176)

def cData1178 : TypedTerm cData1155 cData4 :=
  (.mul cData1158 cData1177)

def cData1179 : TypedTerm cData1155 cData4 :=
  (.mul cData1162 cData1159)

def cData1180 : TypedTerm cData1155 cData4 :=
  (.add cData1178 cData1179)

def cData1181 : TypedFormula cData1155 :=
  (.eq cData1180 cData1167)

def cData1182 : Σ a, TypedTerm cData890 a :=
  ⟨.scalar, cData1119⟩

def cData1183 : Σ a, TypedTerm cData890 a :=
  ⟨.scalar, cData1123⟩

def cProof6 : P :=
  (.eqSubst .scalar cData1171 cData1172 cData1173 cProof1 cProof5)

theorem cAccepted6 : checkTyped inferRule cData890 cData1115 cData1127 cProof6 = true :=
  (NativeJointStructuralComposition.eqSubst inferRule cData890 cData1115 .scalar cData1171 cData1172 cData1173 cData1127 cData1181 cData1182 cData1183 cData1119 cData1123 cProof1 cProof5 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) cAccepted1 cAccepted5 (by rfl))

def cProof7 : P :=
  .sndPair

theorem cAccepted7 : checkTyped inferRule cData890 cData1115 cData1143 cProof7 = true :=
  by decide +kernel

def cProof8 : P :=
  (.eqSymm cProof7)

theorem cAccepted8 : checkTyped inferRule cData890 cData1115 cData1142 cProof8 = true :=
  (NativeJointStructuralComposition.eqSymm inferRule cData890 cData1115 cData1119 cData1123 cProof7 cAccepted7)

def cData1184 : TypedTerm cData890 cData4 :=
  (.mul cData892 cData1119)

def cData1185 : TypedTerm cData890 cData4 :=
  (.add cData1184 cData1130)

def cData1186 : TypedFormula cData890 :=
  (.eq cData1185 cData1116)

def cProof9 : P :=
  .fstPair

theorem cAccepted9 : checkTyped inferRule cData890 cData1115 cData1148 cProof9 = true :=
  by decide +kernel

def cProof10 : P :=
  (.eqSymm cProof9)

theorem cAccepted10 : checkTyped inferRule cData890 cData1115 cData1147 cProof10 = true :=
  (NativeJointStructuralComposition.eqSymm inferRule cData890 cData1115 cData1118 cData1121 cProof9 cAccepted9)

def cData1187 : TypedTerm cData890 cData4 :=
  (.mul cData895 cData1118)

def cData1188 : TypedTerm cData890 cData4 :=
  (.neg cData1187)

def cData1189 : TypedTerm cData890 cData4 :=
  (.add cData1184 cData1188)

def cData1190 : TypedFormula cData890 :=
  (.eq cData1189 cData1116)

def cProof11 : P :=
  (.rule (.inl (.inl (Concise.NativeJointScalarReflectionCore.RuleCode.mk [(.fst (.bound 1)), (.snd (.bound 1)), (.bound 0)] [0] [] (.ideal (.add (.mul (.var 0) (.mul (.var 2) (.conj (.var 0)))) (.neg (.mul (.var 1) (.neg (.mul (.var 2) (.conj (.var 1))))))) (.var 2) [(.var 2)]) (.add (.mul (.fst (.bound 1)) (.mul (.bound 0) (.star (.fst (.bound 1))))) (.neg (.mul (.snd (.bound 1)) (.neg (.mul (.bound 0) (.star (.snd (.bound 1)))))))) (.bound 0)))))

theorem cAccepted11 : checkTyped inferRule cData890 cData1115 cData1190 cProof11 = true :=
  by decide +kernel

def cData1191 : Formula :=
  (.eq (.add (.mul (.fst (.bound 2)) (.mul (.bound 1) (.star (.fst (.bound 2))))) (.neg (.mul (.snd (.bound 2)) (.bound 0)))) (.bound 1))

def cData1192 : TypedTerm cData1155 cData4 :=
  (.mul cData1157 cData1164)

def cData1193 : TypedTerm cData1155 cData4 :=
  (.mul cData1161 cData1159)

def cData1194 : TypedTerm cData1155 cData4 :=
  (.neg cData1193)

def cData1195 : TypedTerm cData1155 cData4 :=
  (.add cData1192 cData1194)

def cData1196 : TypedFormula cData1155 :=
  (.eq cData1195 cData1163)

def cProof12 : P :=
  (.eqSubst .scalar cData1191 cData1153 cData1154 cProof10 cProof11)

theorem cAccepted12 : checkTyped inferRule cData890 cData1115 cData1186 cProof12 = true :=
  (NativeJointStructuralComposition.eqSubst inferRule cData890 cData1115 .scalar cData1191 cData1153 cData1154 cData1186 cData1196 cData1169 cData1170 cData1118 cData1121 cProof10 cProof11 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) cAccepted10 cAccepted11 (by rfl))

def cData1197 : Formula :=
  (.eq (.add (.mul (.fst (.bound 2)) (.bound 0)) (.neg (.mul (.snd (.bound 2)) (.fst (.pair (.neg (.mul (.bound 1) (.star (.snd (.bound 2))))) (.mul (.bound 1) (.star (.fst (.bound 2))))))))) (.bound 1))

def cData1198 : TypedTerm cData1155 cData4 :=
  (.mul cData1157 cData1159)

def cData1199 : TypedTerm cData1155 cData4 :=
  (.mul cData1161 cData1177)

def cData1200 : TypedTerm cData1155 cData4 :=
  (.neg cData1199)

def cData1201 : TypedTerm cData1155 cData4 :=
  (.add cData1198 cData1200)

def cData1202 : TypedFormula cData1155 :=
  (.eq cData1201 cData1163)

def cProof13 : P :=
  (.eqSubst .scalar cData1197 cData1172 cData1173 cProof8 cProof12)

theorem cAccepted13 : checkTyped inferRule cData890 cData1115 cData1132 cProof13 = true :=
  (NativeJointStructuralComposition.eqSubst inferRule cData890 cData1115 .scalar cData1197 cData1172 cData1173 cData1132 cData1202 cData1182 cData1183 cData1119 cData1123 cProof8 cProof12 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) cAccepted8 cAccepted12 (by rfl))

def cProof14 : P :=
  (.conjIntro cProof6 cProof13)

theorem cAccepted14 : checkTyped inferRule cData890 cData1115 cData1133 cProof14 = true :=
  (NativeJointStructuralComposition.conjIntro inferRule cData890 cData1115 cData1127 cData1132 cProof6 cProof13 cAccepted6 cAccepted13)

def cData1203 : TypedTerm cData901 cData4 :=
  (.mul cData904 cData903)

def cData1204 : TypedTerm cData901 cData4 :=
  (.mul cData909 cData908)

def cData1205 : TypedTerm cData901 cData4 :=
  (.add cData1203 cData1204)

def cData1206 : TypedTerm cData901 cData4 :=
  .one

def cData1207 : TypedFormula cData901 :=
  (.eq cData1205 cData1206)

def cData1208 : List Ty :=
  [cData8, cData5, cData4, cData5, cData12, cData2]

def cData1209 : List Ty :=
  [cData16, cData8, cData5, cData4, cData5, cData12, cData2]

def cData1210 : TypedTerm cData1209 cData12 :=
  (.bound (.succ (.succ (.succ (.succ (.succ .zero))))))

def cData1211 : TypedTerm cData1209 cData11 :=
  (.snd cData1210)

def cData1212 : TypedTerm cData1209 cData10 :=
  (.snd cData1211)

def cData1213 : TypedTerm cData1209 cData9 :=
  (.snd cData1212)

def cData1214 : TypedTerm cData1209 cData8 :=
  (.bound (.succ .zero))

def cData1215 : TypedTerm cData1209 cData6 :=
  (.app cData1213 cData1214)

def cData1216 : List Ty :=
  [cData5, cData16, cData8, cData5, cData4, cData5, cData12, cData2]

def cData1217 : TypedTerm cData1216 cData16 :=
  (.bound (.succ .zero))

def cData1218 : List Ty :=
  [cData15, cData5, cData16, cData8, cData5, cData4, cData5, cData12, cData2]

def cData1219 : TypedTerm cData1218 cData15 :=
  (.bound .zero)

def cData1220 : TypedTerm cData1218 cData4 :=
  (.fst cData1219)

def cData1221 : TypedTerm cData1218 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def cData1222 : TypedTerm cData1218 cData4 :=
  .one

def cData1223 : TypedTerm cData1218 cData5 :=
  (.bound (.succ .zero))

def cData1224 : TypedTerm cData1218 cData4 :=
  (.fst cData1223)

def cData1225 : TypedTerm cData1218 cData5 :=
  (.snd cData1219)

def cData1226 : TypedTerm cData1218 cData4 :=
  (.fst cData1225)

def cData1227 : TypedTerm cData1218 cData4 :=
  (.star cData1226)

def cData1228 : TypedTerm cData1218 cData4 :=
  (.mul cData1224 cData1227)

def cData1229 : TypedTerm cData1218 cData4 :=
  (.snd cData1223)

def cData1230 : TypedTerm cData1218 cData4 :=
  (.snd cData1225)

def cData1231 : TypedTerm cData1218 cData4 :=
  (.star cData1230)

def cData1232 : TypedTerm cData1218 cData4 :=
  (.mul cData1229 cData1231)

def cData1233 : TypedTerm cData1218 cData4 :=
  (.add cData1228 cData1232)

def cData1234 : TypedTerm cData1218 cData4 :=
  (.add cData1222 cData1233)

def cData1235 : TypedTerm cData1218 cData4 :=
  (.mul cData1234 cData1234)

def cData1236 : TypedTerm cData1218 cData4 :=
  (.mul cData1235 cData1234)

def cData1237 : TypedTerm cData1218 cData4 :=
  (.neg cData1233)

def cData1238 : TypedTerm cData1218 cData4 :=
  (.add cData1222 cData1237)

def cData1239 : TypedTerm cData1218 cData4 :=
  (.mul cData1238 cData1238)

def cData1240 : TypedTerm cData1218 cData4 :=
  (.mul cData1239 cData1238)

def cData1241 : TypedTerm cData1218 cData4 :=
  (.inv cData1240)

def cData1242 : TypedTerm cData1218 cData4 :=
  (.ite cData1221 cData1236 cData1241)

def cData1243 : TypedTerm cData1218 cData4 :=
  (.mul cData1220 cData1242)

def cData1244 : TypedTerm cData1216 cData4 :=
  (.sum cData1217 cData1243)

def cData1245 : TypedTerm cData1209 cData6 :=
  (.lam cData1244)

def cData1246 : TypedFormula cData1209 :=
  (.eq cData1215 cData1245)

def cData1247 : TypedFormula cData1208 :=
  (.ex cData16 cData1246)

def cData1248 : TypedFormula cData901 :=
  (.all cData8 cData1247)

def cData1249 : TypedTerm cData901 cData12 :=
  (.bound (.succ (.succ (.succ .zero))))

def cData1250 : TypedTerm cData901 cData7 :=
  (.fst cData1249)

def cData1251 : List Ty :=
  [cData5, cData5, cData5, cData4, cData5, cData12, cData2]

def cData1252 : TypedTerm cData1251 cData2 :=
  (.bound (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

def cData1253 : TypedTerm cData1251 cData4 :=
  .one

def cData1254 : TypedTerm cData1251 cData5 :=
  (.bound (.succ .zero))

def cData1255 : TypedTerm cData1251 cData4 :=
  (.fst cData1254)

def cData1256 : TypedTerm cData1251 cData5 :=
  (.bound .zero)

def cData1257 : TypedTerm cData1251 cData4 :=
  (.fst cData1256)

def cData1258 : TypedTerm cData1251 cData4 :=
  (.star cData1257)

def cData1259 : TypedTerm cData1251 cData4 :=
  (.mul cData1255 cData1258)

def cData1260 : TypedTerm cData1251 cData4 :=
  (.snd cData1254)

def cData1261 : TypedTerm cData1251 cData4 :=
  (.snd cData1256)

def cData1262 : TypedTerm cData1251 cData4 :=
  (.star cData1261)

def cData1263 : TypedTerm cData1251 cData4 :=
  (.mul cData1260 cData1262)

def cData1264 : TypedTerm cData1251 cData4 :=
  (.add cData1259 cData1263)

def cData1265 : TypedTerm cData1251 cData4 :=
  (.add cData1253 cData1264)

def cData1266 : TypedTerm cData1251 cData4 :=
  (.mul cData1265 cData1265)

def cData1267 : TypedTerm cData1251 cData4 :=
  (.mul cData1266 cData1265)

def cData1268 : TypedTerm cData1251 cData4 :=
  (.neg cData1264)

def cData1269 : TypedTerm cData1251 cData4 :=
  (.add cData1253 cData1268)

def cData1270 : TypedTerm cData1251 cData4 :=
  (.mul cData1269 cData1269)

def cData1271 : TypedTerm cData1251 cData4 :=
  (.mul cData1270 cData1269)

def cData1272 : TypedTerm cData1251 cData4 :=
  (.inv cData1271)

def cData1273 : TypedTerm cData1251 cData4 :=
  (.ite cData1252 cData1267 cData1272)

def cData1274 : TypedTerm cData922 cData6 :=
  (.lam cData1273)

def cData1275 : TypedTerm cData901 cData7 :=
  (.lam cData1274)

def cData1276 : TypedFormula cData901 :=
  (.eq cData1250 cData1275)

def cData1277 : TypedTerm cData901 cData11 :=
  (.snd cData1249)

def cData1278 : TypedTerm cData901 cData4 :=
  (.fst cData1277)

def cData1279 : TypedTerm cData901 cData4 :=
  (.star cData1278)

def cData1280 : TypedTerm cData901 cData4 :=
  (.mul cData1279 cData1278)

def cData1281 : TypedFormula cData901 :=
  (.eq cData1280 cData1206)

def cData1282 : TypedTerm cData901 cData10 :=
  (.snd cData1277)

def cData1283 : TypedTerm cData901 cData5 :=
  (.fst cData1282)

def cData1284 : TypedTerm cData901 cData4 :=
  (.fst cData1283)

def cData1285 : TypedTerm cData901 cData4 :=
  (.star cData1284)

def cData1286 : TypedTerm cData901 cData4 :=
  (.mul cData1285 cData1284)

def cData1287 : TypedTerm cData901 cData4 :=
  (.snd cData1283)

def cData1288 : TypedTerm cData901 cData4 :=
  (.star cData1287)

def cData1289 : TypedTerm cData901 cData4 :=
  (.mul cData1288 cData1287)

def cData1290 : TypedTerm cData901 cData4 :=
  (.add cData1286 cData1289)

def cData1291 : TypedFormula cData901 :=
  (.eq cData1290 cData1206)

def cData1292 : TypedFormula cData901 :=
  (.conj cData1281 cData1291)

def cData1293 : TypedFormula cData901 :=
  (.conj cData1276 cData1292)

def cData1294 : TypedFormula cData901 :=
  (.conj cData1248 cData1293)

def cData1295 : List (TypedFormula cData901) :=
  [cData1207, cData1294]

def cData1296 : List (TypedFormula cData901) :=
  [cData921, cData1207, cData1294]

def cData1297 : TypedFormula cData901 :=
  (.imp cData914 cData1138)

def cData1298 : List (TypedFormula cData901) :=
  [cData914, cData921, cData1207, cData1294]

def cData1299 : TypedFormula cData901 :=
  (.imp cData920 cData1138)

def cData1300 : List (TypedFormula cData901) :=
  [cData920, cData914, cData921, cData1207, cData1294]

def cData1301 : TypedTerm cData901 cData4 :=
  (.fst cData1137)

def cData1302 : TypedFormula cData901 :=
  (.eq cData906 cData1301)

def cData1303 : TypedFormula cData901 :=
  (.eq cData906 cData1135)

def cProof15 : P :=
  (.rule (.inl (.inl (Concise.NativeJointScalarReflectionCore.RuleCode.mk [(.fst (.bound 2)), (.snd (.bound 2)), (.bound 1), (.fst (.bound 0)), (.snd (.bound 0))] [3, 1, 0] [] (.ideal (.var 3) (.neg (.mul (.var 2) (.conj (.var 1)))) [(.neg (.var 3)), (.var 0), (.neg (.conj (.var 1)))]) (.fst (.bound 0)) (.neg (.mul (.bound 1) (.star (.snd (.bound 2)))))))))

theorem cAccepted15 : checkTyped inferRule cData901 cData1300 cData1303 cProof15 = true :=
  by decide +kernel
end Concise.NativeJointCompositionalCertificate
