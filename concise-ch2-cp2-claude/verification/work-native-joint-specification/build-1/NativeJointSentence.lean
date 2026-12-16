import NativeJointSyntax

/-! Literal syntax for the full defining relation and its unique whole output.
No constructor is named after a geometric theorem. The last theorem proves
only that this closed sentence is well typed, not that it is true. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointSentence
open NativeJointSyntax

def pointTy : Ty := .prod .scalar .scalar
def rowTy : Ty := .prod .scalar pointTy
def sectionTy : Ty := .arrow pointTy .scalar
def kernelTy : Ty := .arrow pointTy sectionTy
def stateTy : Ty := .prod kernelTy (.prod .scalar (.prod pointTy (.arrow .index sectionTy)))
def outputTy : Ty := .prod kernelTy stateTy

def inputKernel (s : Term) : Term := .fst s
def phase (s : Term) : Term := .fst (.snd s)
def direction (s : Term) : Term := .fst (.snd (.snd s))
def content (s i : Term) : Term := .app (.snd (.snd (.snd s))) i

def sub (a b : Term) : Term := .add a (.neg b)
def cube (a : Term) : Term := .mul (.mul a a) a

def overlap (z w : Term) : Term :=
  .add (.mul (.fst z) (.star (.fst w))) (.mul (.snd z) (.star (.snd w)))

def kernel (face z w : Term) : Term :=
  .ite face (cube (.add .one (overlap z w))) (.inv (cube (sub .one (overlap z w))))

def pair00 (u v : Term) : Term := sub (.mul (.fst u) (.star (.fst v))) (.mul (.fst v) (.star (.fst u)))
def pair01 (u v : Term) : Term := sub (.mul (.fst u) (.star (.snd v))) (.mul (.fst v) (.star (.snd u)))
def pair10 (u v : Term) : Term := sub (.mul (.snd u) (.star (.fst v))) (.mul (.snd v) (.star (.fst u)))
def pair11 (u v : Term) : Term := sub (.mul (.snd u) (.star (.snd v))) (.mul (.snd v) (.star (.snd u)))
def trace (u v : Term) : Term := .add (pair00 u v) (pair11 u v)

/-- All four exact entries of pairBlock + trace(pairBlock) I. -/
def applyReturn (u v z : Term) : Term :=
  .pair
    (.add (.mul (.add (pair00 u v) (trace u v)) (.fst z)) (.mul (pair01 u v) (.snd z)))
    (.add (.mul (pair10 u v) (.fst z)) (.mul (.add (pair11 u v) (trace u v)) (.snd z)))

def rowsSection (face rows : Term) : Term :=
  lambda 13 pointTy <| sum 14 rows <|
    .mul (.fst (.free 14)) (kernel face (.free 13) (.snd (.free 14)))

def movedRowsSection (face u v rows : Term) : Term :=
  lambda 13 pointTy <| sum 14 rows <|
    .mul (.fst (.free 14))
      (kernel face (.free 13) (applyReturn u v (.snd (.free 14))))

/-- Explicit finite generation of every indexed input or output section. -/
def generated (face s : Term) : Formula :=
  all 5 .index <| NativeJointSyntax.exists 6 (.list rowTy) <|
    .eq (content s (.free 5)) (rowsSection face (.free 6))

/-- Original kernel equality, unit phase and unit direction; norm conditions
are represented by their scalar star-polynomial equivalents. -/
def admitted (face s : Term) : Formula :=
  .conj (.eq (inputKernel s) (lambda 9 pointTy (lambda 10 pointTy (kernel face (.free 9) (.free 10))))) <|
  .conj (.eq (.mul (.star (phase s)) (phase s)) .one) <|
    .eq (.add (.mul (.star (.fst (direction s))) (.fst (direction s)))
      (.mul (.star (.snd (direction s))) (.snd (direction s)))) .one

def companionRelation (s μ : Term) : Formula :=
  .conj
    (.eq (.add (.mul (.star (.fst (direction s))) (.fst μ))
      (.mul (.star (.snd (direction s))) (.snd μ))) .zero)
    (.eq (sub (.mul (.fst (direction s)) (.snd μ))
      (.mul (.snd (direction s)) (.fst μ))) (phase s))

/-- This single companion variable occurs in every return and content term. -/
def outputFields (face s y μ : Term) : Formula :=
  .conj (.eq (.fst y)
    (lambda 9 pointTy (lambda 10 pointTy
      (.app (.app (inputKernel s) (applyReturn (direction s) μ (.free 9)))
        (applyReturn (direction s) μ (.free 10)))))) <|
  .conj (.eq (inputKernel (.snd y)) (.fst y)) <|
  .conj (.eq (phase (.snd y)) (phase s)) <|
  .conj (.eq (direction (.snd y)) (applyReturn (direction s) μ (direction s))) <|
    all 11 .index <| all 12 (.list rowTy) <|
      .imp (.eq (content s (.free 11)) (rowsSection face (.free 12)))
        (.eq (content (.snd y) (.free 11))
          (movedRowsSection face (direction s) μ (.free 12)))

/-- The complete source relation; output span membership is an explicit
raw-state condition, replacing the implicit subtype in the source state. -/
def relation (face s y : Term) : Formula :=
  .conj (generated face (.snd y)) <|
  .conj (admitted face s) <|
    NativeJointSyntax.exists 3 pointTy <|
      .conj (companionRelation s (.free 3)) (outputFields face s y (.free 3))

/-- The same whole y occurs in existence and in universal whole-output equality. -/
def uniqueOutput (face s : Term) : Formula :=
  NativeJointSyntax.exists 2 outputTy <|
    .conj (relation face s (.free 2)) <|
      all 4 outputTy <|
        .imp (relation face s (.free 4)) (.eq (.free 4) (.free 2))

/-- One closed sentence includes both compact faces and arbitrary raw states.
The external semantic model supplies an arbitrary Index type and scalar field. -/
def sentence : Formula :=
  all 0 .boolean <| all 1 stateTy <|
    .imp (.conj (generated (.free 0) (.free 1)) (admitted (.free 0) (.free 1)))
      (uniqueOutput (.free 0) (.free 1))

theorem sentence_well_formed : wellFormed [] sentence = true := by decide

end Concise.NativeJointSentence
