import NativeJointSentence
open Concise.NativeJointSyntax
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def outTy : Ty → String
  | .scalar => ".scalar"
  | .boolean => ".boolean"
  | .index => ".index"
  | .prod a b => "(.prod " ++ outTy a ++ " " ++ outTy b ++ ")"
  | .arrow a b => "(.arrow " ++ outTy a ++ " " ++ outTy b ++ ")"
  | .list a => "(.list " ++ outTy a ++ ")"
def outVar : Nat → String
  | 0 => ".zero"
  | n+1 => "(.succ " ++ outVar n ++ ")"
def outTerm : Term → String
  | .bound n => "(.bound " ++ outVar n ++ ")"
  | .free _ => "UNBOUND_FREE_VARIABLE"
  | .zero => ".zero"
  | .one => ".one"
  | .boolean b => if b then "(.boolean true)" else "(.boolean false)"
  | .neg a => "(.neg " ++ outTerm a ++ ")"
  | .add a b => "(.add " ++ outTerm a ++ " " ++ outTerm b ++ ")"
  | .mul a b => "(.mul " ++ outTerm a ++ " " ++ outTerm b ++ ")"
  | .inv a => "(.inv " ++ outTerm a ++ ")"
  | .star a => "(.star " ++ outTerm a ++ ")"
  | .pair a b => "(.pair " ++ outTerm a ++ " " ++ outTerm b ++ ")"
  | .fst a => "(.fst " ++ outTerm a ++ ")"
  | .snd a => "(.snd " ++ outTerm a ++ ")"
  | .lam a b => "(.lam (a := " ++ outTy a ++ ") " ++ outTerm b ++ ")"
  | .app a b => "(.app " ++ outTerm a ++ " " ++ outTerm b ++ ")"
  | .nil a => "(.nil (a := " ++ outTy a ++ "))"
  | .cons a b => "(.cons " ++ outTerm a ++ " " ++ outTerm b ++ ")"
  | .map a b => "(.map " ++ outTerm a ++ " " ++ outTerm b ++ ")"
  | .sum a b => "(.sum " ++ outTerm a ++ " " ++ outTerm b ++ ")"
  | .ite c a b => "(.ite " ++ outTerm c ++ " " ++ outTerm a ++ " " ++ outTerm b ++ ")"
def outFormula : Formula → String
  | .truth => ".truth"
  | .falsity => ".falsity"
  | .eq a b => "(.eq " ++ outTerm a ++ " " ++ outTerm b ++ ")"
  | .conj p q => "(.conj " ++ outFormula p ++ " " ++ outFormula q ++ ")"
  | .imp p q => "(.imp " ++ outFormula p ++ " " ++ outFormula q ++ ")"
  | .all a p => "(.all " ++ outTy a ++ " " ++ outFormula p ++ ")"
  | .ex a p => "(.ex " ++ outTy a ++ " " ++ outFormula p ++ ")"
#eval IO.FS.writeFile "typed-sentence-expression.txt" (outFormula Concise.NativeJointSentence.sentence)
