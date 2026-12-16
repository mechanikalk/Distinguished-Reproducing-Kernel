import NativeJointScalarReflectionCore

/-! A complete closed raw logical certificate for companion existence and
whole-pair uniqueness. Its four algebraic steps use generic polynomial ideal
reflection; pair projections are transported with ordinary equality rules.
No companion theorem or distinguished companion acceptance rule is imported. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointCompanionCertificate
open NativeJointSyntax NativeJointExtensible
abbrev P := Proof NativeJointScalarReflectionCore.RuleCode
abbrev A := NativeGeometryCore.Term

def pairTy : Ty := .prod .scalar .scalar
def sub (s t : Term) : Term := .add s (.neg t)
def norm (a b : Term) : Term := .add (.mul (.star a) a) (.mul (.star b) b)
def orth (a b x y : Term) : Term := .add (.mul (.star a) x) (.mul (.star b) y)
def det (a b x y : Term) : Term := sub (.mul a y) (.mul b x)
def first (b delta : Term) : Term := .neg (.mul delta (.star b))
def second (a delta : Term) : Term := .mul delta (.star a)
def witness (u delta : Term) : Term := .pair (first (.snd u) delta) (second (.fst u) delta)
def unit (u : Term) : Formula := .eq (norm (.fst u) (.snd u)) .one
def companion (u delta mu : Term) : Formula :=
  .conj (.eq (orth (.fst u) (.snd u) (.fst mu) (.snd mu)) .zero)
    (.eq (det (.fst u) (.snd u) (.fst mu) (.snd mu)) delta)

def sentence : Formula :=
  all 0 pairTy (all 1 .scalar
    (.imp (unit (.free 0))
      (exist 2 pairTy (.conj (companion (.free 0) (.free 1) (.free 2))
        (all 3 pairTy (.imp (companion (.free 0) (.free 1) (.free 3))
          (.eq (.free 3) (.free 2)))))))

theorem sentence_well_formed : wellFormed [] sentence = true := by decide

/-- Scalar substitution introduces exactly one fresh binder in the template. -/
def transport (template : Formula) (left right : Term) (equality prior : P) : P :=
  .eqSubst .scalar (abstractFormula 999 0 template) left right equality prior

def reflect (atoms : List Term) (indices : List Nat) (left right : Term)
    (a b : A) (coefficients : List A) : P :=
  .rule { atoms := atoms, equationIndices := indices, guardIndices := [],
    proof := .ideal a b coefficients, left := left, right := right }

def aa : A := .var 0
def ab : A := .var 1
def adelta : A := .var 2
def ax : A := .var 3
def ay : A := .var 4
def afirst : A := .neg (.mul adelta (.conj ab))
def asecond : A := .mul adelta (.conj aa)
def aorth (x y : A) : A := .add (.mul (.conj aa) x) (.mul (.conj ab) y)
def adet (x y : A) : A := .add (.mul aa y) (.neg (.mul ab x))

/-- Context is [delta,u], with the unit equation as hypothesis0. -/
def existenceOrthogonal : P :=
  let a := Term.fst (.bound 1)
  let b := Term.snd (.bound 1)
  let delta := Term.bound 0
  let x := first b delta
  let y := second a delta
  let mu := Term.pair x y
  let base := reflect [a,b,delta] [0] (orth a b x y) .zero
    (aorth afirst asecond) .zero [.zero]
  let left := transport (.eq (orth a b (.free 999) y) .zero)
    x (.fst mu) (.eqSymm .fstPair) base
  transport (.eq (orth a b (.fst mu) (.free 999)) .zero)
    y (.snd mu) (.eqSymm .sndPair) left

def existenceDeterminant : P :=
  let a := Term.fst (.bound 1)
  let b := Term.snd (.bound 1)
  let delta := Term.bound 0
  let x := first b delta
  let y := second a delta
  let mu := Term.pair x y
  let base := reflect [a,b,delta] [0] (det a b x y) delta
    (adet afirst asecond) adelta [adelta]
  let left := transport (.eq (det a b (.free 999) y) delta)
    x (.fst mu) (.eqSymm .fstPair) base
  transport (.eq (det a b (.fst mu) (.free 999)) delta)
    y (.snd mu) (.eqSymm .sndPair) left

/-- Context is [nu,delta,u]. Hypotheses are [det,orth,companion,unit].
Reflection explicitly selects [unit,orth,det] in that order. -/
def uniquenessFirst : P :=
  let a := Term.fst (.bound 2)
  let b := Term.snd (.bound 2)
  let delta := Term.bound 1
  let x := Term.fst (.bound 0)
  let y := Term.snd (.bound 0)
  let w := first b delta
  .eqTrans w
    (reflect [a,b,delta,x,y] [3,1,0] x w ax afirst [.neg ax,aa,.neg (.conj ab)])
    (.eqSymm .fstPair)

def uniquenessSecond : P :=
  let a := Term.fst (.bound 2)
  let b := Term.snd (.bound 2)
  let delta := Term.bound 1
  let x := Term.fst (.bound 0)
  let y := Term.snd (.bound 0)
  let w := second a delta
  .eqTrans w
    (reflect [a,b,delta,x,y] [3,1,0] y w ay asecond [.neg ay,ab,.conj aa])
    (.eqSymm .sndPair)

def uniqueness : P :=
  let a := Term.fst (.bound 2)
  let b := Term.snd (.bound 2)
  let delta := Term.bound 1
  let x := Term.fst (.bound 0)
  let y := Term.snd (.bound 0)
  let orthogonal := Formula.eq (orth a b x y) .zero
  let determinant := Formula.eq (det a b x y) delta
  .impElim orthogonal
    (.impIntro (.impElim determinant
      (.impIntro (.prodExt uniquenessFirst uniquenessSecond))
      (.conjRight orthogonal (.hyp 1))))
    (.conjLeft determinant (.hyp 0))

def certificate : P :=
  .allIntro (.allIntro (.impIntro
    (.exIntro (witness (.bound 1) (.bound 0))
      (.conjIntro (.conjIntro existenceOrthogonal existenceDeterminant)
        (.allIntro (.impIntro uniqueness))))))

theorem accepted : check NativeJointScalarReflectionCore.inferRule certificate sentence = true := by
  decide

end Concise.NativeJointCompanionCertificate
