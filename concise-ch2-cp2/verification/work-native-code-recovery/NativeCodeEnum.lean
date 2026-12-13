import NativeProfileSolution

/-! Visit pairs along successive diagonals and integers in the order
0, −1, 1, −2, … . The enumeration is of the codes themselves, so
different presentations of the same Gaussian rational remain distinct. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile

private def advance : Nat × Nat → Nat × Nat
  | (0,y) => (y.succ,0)
  | (x+1,y) => (x,y.succ)

private def visit : Nat → Nat × Nat := Nat.rec (0,0) (fun _ => advance)
private def start : Nat → Nat := Nat.rec 0 (fun n s => (s+n).succ)
private def number (p : Nat × Nat) := start (p.1+p.2) + p.2

private theorem across (k x y : Nat) (init : visit k=(x+y,0)) :
    visit (k+y)=(x,y) := by
  induction y generalizing x with
  | zero => exact init
  | succ y ih =>
    have step : visit k=(x.succ+y,0) := by rw [Nat.succ_add]; exact init
    exact congrArg advance (ih _ step)

private theorem first (n : Nat) : visit (start n)=(n,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have init : visit (start n)=(0+n,0) := by rw [Nat.zero_add]; exact ih
    exact congrArg advance (across _ _ _ init)

private theorem visit_number (p : Nat × Nat) : visit (number p)=p :=
  across _ _ _ (first (p.1+p.2))

private theorem number_advance (p : Nat × Nat) : number (advance p)=(number p).succ := by
  rcases p with ⟨_|x,y⟩
  · change start y.succ=(start (0+y)+y).succ
    rw [Nat.zero_add]
    rfl
  · change (start (x+y.succ)+y).succ=(start (x.succ+y)+y).succ
    rw [Nat.succ_add]
    rfl

private theorem number_visit (n : Nat) : number (visit n)=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (number_advance (visit n)).trans (congrArg Nat.succ ih)

private def turnSign : Int → Int
  | .ofNat n => .negSucc n
  | .negSucc n => .ofNat n.succ

private def integer : Nat → Int := Nat.rec (.ofNat 0) (fun _ => turnSign)
private def position : Int → Nat
  | .ofNat n => n+n
  | .negSucc n => (n+n).succ

private theorem even (n : Nat) : integer (n+n)=Int.ofNat n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change integer (n.succ+n).succ=Int.ofNat n.succ
    rw [Nat.succ_add]
    exact congrArg turnSign (congrArg turnSign ih)

private theorem integer_position (z : Int) : integer (position z)=z := by
  cases z with
  | ofNat n => exact even n
  | negSucc n => exact congrArg turnSign (even n)

private theorem position_integer (n : Nat) : position (integer n)=n := by
  have next (z : Int) : position (turnSign z)=(position z).succ := by
    cases z with
    | ofNat => rfl
    | negSucc m => exact congrArg Nat.succ (Nat.succ_add m m)
  induction n with
  | zero => rfl
  | succ n ih => exact (next (integer n)).trans (congrArg Nat.succ ih)

def codeIndex (z : GaussianCode) :=
  number (position z.re,number (position z.im,z.den))

def readCode (n : Nat) : GaussianCode :=
  let u := visit n
  let v := visit u.2
  ⟨integer u.1,integer v.1,v.2⟩

theorem read_index (z : GaussianCode) : readCode (codeIndex z)=z := by
  unfold readCode codeIndex
  rw [visit_number]
  change GaussianCode.mk (integer (position z.re))
    (integer (visit (number (position z.im,z.den))).1) (visit (number (position z.im,z.den))).2=z
  rw [visit_number,integer_position]
  change GaussianCode.mk z.re (integer (position z.im)) z.den=z
  rw [integer_position]

theorem index_read (n : Nat) : codeIndex (readCode n)=n := by
  change number (position (integer (visit n).1),
    number (position (integer (visit (visit n).2).1),(visit (visit n).2).2))=n
  rw [position_integer,position_integer]
  change number ((visit n).1,number (visit (visit n).2))=n
  rw [number_visit]
  exact number_visit n

variable {X : Type} {Q : X → X → Prop} {e f i : X}

theorem sequence_iff_function :
    (∃ U : Nat → X, ∀ n, PointEncoded Q e f i (readCode n) (U n)) ↔
    ∃ F : GaussianCode → X, ∀ z, PointEncoded Q e f i z (F z) := by
  constructor
  · rintro ⟨U,g⟩
    refine ⟨fun z => U (codeIndex z),?_⟩
    intro z
    have test := g (codeIndex z)
    rw [read_index] at test
    exact test
  · rintro ⟨F,g⟩
    exact ⟨fun n => F (readCode n),fun n => g (readCode n)⟩

theorem uniform_iff_function (enc : ∀ z, ∃ x, PointEncoded Q e f i z x) :
    Uniform Q e f i ↔ ∃ F : GaussianCode → X, ∀ z, PointEncoded Q e f i z (F z) := by
  constructor
  · exact fun u => sequence_iff_function.mp (u readCode (fun n => enc (readCode n)))
  · rintro ⟨F,g⟩ C _
    exact ⟨fun n => F (C n),fun n => g (C n)⟩

theorem uniform_iff_sequence (enc : ∀ z, ∃ x, PointEncoded Q e f i z x) :
    Uniform Q e f i ↔ ∃ U : Nat → X, ∀ n, PointEncoded Q e f i (readCode n) (U n) :=
  (uniform_iff_function enc).trans sequence_iff_function.symm

#print axioms codeIndex
#print axioms readCode
#print axioms read_index
#print axioms index_read
#print axioms sequence_iff_function
#print axioms uniform_iff_function
#print axioms uniform_iff_sequence
end Concise.NativeIncidenceDiagram.LocalBook.Profile
