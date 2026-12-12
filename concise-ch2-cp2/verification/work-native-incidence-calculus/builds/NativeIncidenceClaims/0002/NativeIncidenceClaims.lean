import NativeClosureProof

/-! Object language for the incidence constraints. The numbers are wire
indices. Each has a fixed mathematical interpretation at any dimension
and any pair and binary relation. Unknown indices denote false. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceClaims
open NativeClosureProof NativeCompletedScalarAlgebra
open NativeSelection (Vec generator overlap generatorTrace pairTrace Admits Joint kernel zeroVec smul)
open NativeRelationSelection (Relation returned orthogonal Decodes Renders)
open NativeIncidence (line)

abbrev matching : Nat := 0
abbrev marked : Nat := 1
abbrev repeats : Nat := 2
abbrev incident : Nat := 3
abbrev splitMark : Nat := 4
abbrev splitStar : Nat := 5
abbrev movedUnit : Nat := 6
abbrev couplingZero : Nat := 7
abbrev positiveAnchor : Nat := 8
abbrev balancedPair : Nat := 9
abbrev balancedTrace : Nat := 10
abbrev nonempty : Nat := 11
abbrev notOne : Nat := 12
abbrev separatesZero : Nat := 13
abbrev trivialNull : Nat := 14
abbrev bounded : Nat := 15
abbrev two : Nat := 16
abbrev preservesZero : Nat := 17
abbrev isometric : Nat := 18
abbrev unit : Nat := 19
abbrev admits : Nat := 20
abbrev square : Nat := 21
abbrev canonical : Nat := 22
abbrev decoding : Nat := 23
abbrev returnedDecoding : Nat := 24
abbrev lineZero : Nat := 25
abbrev varies : Nat := 26
abbrev joint : Nat := 27
abbrev inverse : Nat := 28
abbrev renders : Nat := 29

def holds {m : Nat} (u v : Vec m) (P : Relation m) : Interpretation :=
  let w := generator u v u
  fun i => match i with
    | 0 => ∀ x y, returned u v P x y ↔ orthogonal x y
    | 1 => returned u v P (line u v 1) u
    | 2 => ∀ x y, returned u v (returned u v P) x y ↔ returned u v P x y
    | 3 => orthogonal (line u v 1) u
    | 4 => 1+(-overlap w w+overlap w u)=0
    | 5 => 1+(-overlap w w+ -overlap w u)=0
    | 6 => overlap w w=1
    | 7 => overlap w u=0
    | 8 => overlap u u≠0
    | 9 => pairTrace u v=0
    | 10 => generatorTrace u v=0
    | 11 => m≠0
    | 12 => m≠1
    | 13 => ∀ x, x≠zeroVec m → ∃ y, returned u v P x y ∧ ¬ returned u v P (zeroVec m) y
    | 14 => ∀ x, generator u v x=zeroVec m → x=zeroVec m
    | 15 => m≤2
    | 16 => m=2
    | 17 => ∀ x y, orthogonal (generator u v x) (generator u v y) ↔ orthogonal x y
    | 18 => ∀ x y, overlap (generator u v x) (generator u v y)=overlap x y
    | 19 => overlap u u=1
    | 20 => ∀ sign, Admits sign u v
    | 21 => ∀ x, generator u v (generator u v x)=smul (-1) x
    | 22 => P=orthogonal
    | 23 => ∀ g, Decodes P g ↔ g=overlap
    | 24 => ∀ g, Decodes (returned u v P) g ↔ g=overlap
    | 25 => ∀ t, orthogonal (line u v t) u
    | 26 => (∀ t, returned u v P (line u v t) u) ∧ ¬ returned u v P (zeroVec m) u
    | 27 => Joint u v
    | 28 => ∀ x, generator u v (smul (-1) (generator u v x))=x ∧ smul (-1) (generator u v (generator u v x))=x
    | 29 => ∀ k, Renders P k ↔ k=fun sign => kernel sign
    | _ => False

def markRules : Table := [
  ([matching, marked], incident),
  ([incident], splitMark),
  ([splitMark], splitStar),
  ([splitMark, splitStar], movedUnit),
  ([splitMark, splitStar], couplingZero),
  ([movedUnit], positiveAnchor),
  ([couplingZero, positiveAnchor], balancedPair),
  ([balancedPair], balancedTrace)]

def rankRules : Table := [
  ([movedUnit], nonempty),
  ([movedUnit, balancedTrace], notOne),
  ([matching], separatesZero),
  ([separatesZero], trivialNull),
  ([trivialNull, balancedTrace], bounded),
  ([nonempty, notOne, bounded], two),
  ([matching], returnedDecoding),
  ([movedUnit, couplingZero], lineZero),
  ([matching, lineZero], varies)]

def returnRules : Table := [
  ([matching, repeats], preservesZero),
  ([preservesZero], isometric),
  ([isometric, movedUnit], unit),
  ([isometric], admits),
  ([isometric], square),
  ([unit, balancedTrace, admits], joint),
  ([square], inverse),
  ([matching, repeats, inverse], canonical),
  ([canonical], decoding),
  ([decoding], renders)]

def converseRules : Table := [
  ([joint], unit),
  ([joint], balancedTrace),
  ([joint], admits),
  ([admits, two], isometric),
  ([balancedTrace], balancedPair),
  ([balancedPair], couplingZero),
  ([unit, isometric], movedUnit),
  ([isometric, canonical], matching),
  ([matching, isometric], repeats),
  ([lineZero, matching], marked),
  ([unit], nonempty),
  ([unit, balancedTrace, trivialNull], notOne),
  ([admits], trivialNull)]

def theory := markRules ++ rankRules ++ returnRules ++ converseRules

theorem step {V : Interpretation} {r : Rule} {T : Table}
    (hr : Valid V r) (hT : Models V T) : Models V (r::T) := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl|hs
  · exact hr
  · exact hT _ hs

theorem doneSteps {V : Interpretation} : Models V [] := by
  intro r hr
  contradiction

theorem unary {V : Interpretation} {a b : Nat} (h : V a → V b) : Valid V ([a],b) :=
  fun hx => h (hx a (by simp))

theorem binary {V : Interpretation} {a b c : Nat} (h : V a → V b → V c) :
    Valid V ([a,b],c) := fun hx => h (hx a (by simp)) (hx b (by simp))

theorem ternary {V : Interpretation} {a b c d : Nat} (h : V a → V b → V c → V d) :
    Valid V ([a,b,c],d) := fun hx => h (hx a (by simp)) (hx b (by simp)) (hx c (by simp))

theorem join {V : Interpretation} {T U : Table} (h : Models V T) (g : Models V U) :
    Models V (T++U) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (h _) (g _)

end Concise.NativeIncidenceClaims
