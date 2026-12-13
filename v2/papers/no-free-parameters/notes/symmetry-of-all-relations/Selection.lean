import PairOrbits

/-! Derive the allowed coefficients from exact reproduction with counting
measure. The four variables are independent. No scale or ratio is assumed. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Six

def pattern (a b c d : Rat) (x y : Pt) : Rat :=
  if side x y then (if column x y then a else b)
  else (if column x y then c else d)

def Equations (a b c d : Rat) :=
  a*a + 2*b*b + c*c + 2*d*d = a ∧
  2*a*b + b*b + 2*c*d + d*d = b ∧
  2*a*c + 4*b*d = c ∧
  2*a*d + 2*b*c + 2*b*d = d

theorem equations {a b c d : Rat} (h : square sites (pattern a b c d) = pattern a b c d) :
    Equations a b c d := by
  have row := congrFun h (false,Col.a)
  have ha := congrFun row (false,Col.a)
  have hb := congrFun row (false,Col.b)
  have hc := congrFun row (true,Col.a)
  have hd := congrFun row (true,Col.b)
  simp [square,sites,List.sum_cons,pattern,side,column] at ha hb hc hd
  unfold Equations
  grind only

theorem bit (x : Rat) (h : x*x = x) : x = 0 ∨ x = 1 := by
  grind only

theorem modes {a b c d : Rat} (h : Equations a b c d) :
    let p := a + 2*b + c + 2*d
    let q := a + 2*b - c - 2*d
    let r := a - b + c - d
    let t := a - b - c + d
    (p = 0 ∨ p = 1) ∧ (q = 0 ∨ q = 1) ∧ (r = 0 ∨ r = 1) ∧ (t = 0 ∨ t = 1) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  refine ⟨bit _ ?_,bit _ ?_,bit _ ?_,bit _ ?_⟩ <;> grind only

/-- Orbit separation leaves four of the sixteen possible projectors. -/
def Distinct (a b c d : Rat) :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def Options (a b c d : Rat) :=
  (a = 1/2 ∧ b = 0 ∧ c = -1/6 ∧ d = 1/3) ∨
  (a = 1/2 ∧ b = 0 ∧ c = 1/6 ∧ d = -1/3) ∨
  (a = 2/3 ∧ b = 1/6 ∧ c = 1/3 ∧ d = -1/6) ∨
  (a = 1/3 ∧ b = -1/6 ∧ c = -1/3 ∧ d = 1/6)

theorem classify {a b c d : Rat} (h : Equations a b c d) (sep : Distinct a b c d) :
    Options a b c d := by
  unfold Distinct at sep
  unfold Options
  rcases modes h with ⟨p|p,q|q,r|r,t|t⟩ <;> grind only

theorem entries {H : Kernel Pt} (complete : PairComplete law H) :
    ∃ a b c d, H = pattern a b c d ∧ Distinct a b c d := by
  have test (x y z w : Pt) := (complete x y z w).trans (orbit_types x y z w).symm
  let i := (false,Col.a)
  let j := (false,Col.b)
  let k := (true,Col.a)
  let l := (true,Col.b)
  refine ⟨H i i,H i j,H i k,H i l,?_,?_⟩
  · funext x y
    unfold pattern
    cases hs : side x y <;> cases hc : column x y <;>
      simp only [Bool.false_eq_true, if_true, if_false] <;>
      apply (test _ _ _ _).mpr <;> exact ⟨hs,hc⟩
  · unfold Distinct
    repeat' apply And.intro
    all_goals rw [Ne, test]; decide +kernel

theorem sufficient {a b c d : Rat} (h : Options a b c d) :
    PairComplete law (pattern a b c d) ∧ square sites (pattern a b c d) = pattern a b c d := by
  constructor
  · have sep : Distinct a b c d := by
      unfold Options at h
      unfold Distinct
      grind only
    intro x y z w
    rw [← orbit_types]
    unfold pattern
    unfold Distinct at sep
    split <;> split <;> split <;> split <;> grind only
  · funext x y
    rcases x with ⟨s,i⟩
    rcases y with ⟨t,j⟩
    rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      cases s <;> cases t <;> cases i <;> cases j <;> decide +kernel

theorem all_solutions (H : Kernel Pt) :
    (PairComplete law H ∧ square sites H = H) ↔
      ∃ a b c d, H = pattern a b c d ∧ Options a b c d := by
  constructor
  · rintro ⟨complete,h⟩
    obtain ⟨a,b,c,d,rfl,dist⟩ := entries complete
    exact ⟨_,_,_,_,rfl,classify (equations h) dist⟩
  · rintro ⟨_,_,_,_,rfl,opt⟩
    exact sufficient opt

abbrev zeros (H : Kernel Pt) (x y : Pt) := H x y = 0

theorem zero_options {H : Kernel Pt} (complete : PairComplete law H)
    (fixed : square sites H = H) : zeros H = Q ∨ ∀ x y, ¬ zeros H x y := by
  obtain ⟨a,b,c,d,rfl,h⟩ := (all_solutions H).mp ⟨complete,fixed⟩
  rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · left
    funext x y
    apply propext
    rcases x with ⟨s,i⟩
    rcases y with ⟨t,j⟩
    cases s <;> cases t <;> cases i <;> cases j <;> decide +kernel
  · left
    funext x y
    apply propext
    rcases x with ⟨s,i⟩
    rcases y with ⟨t,j⟩
    cases s <;> cases t <;> cases i <;> cases j <;> decide +kernel
  all_goals
    right
    rintro ⟨s,i⟩ ⟨t,j⟩
    cases s <;> cases t <;> cases i <;> cases j <;> decide +kernel

/-- Even an arbitrary choice among all the exact solutions cannot give
the proposed geometry, with incidence defined by a zero comparison. -/
theorem obstruction_all {H : Kernel Pt} (complete : PairComplete law H)
    (fixed : square sites H = H) (e f i : Pt) : ¬ LocalBook.Pressure (zeros H) e f i := by
  rcases zero_options complete fixed with eq|empty
  · rw [eq]
    exact no_pressure e f i
  · intro p
    obtain ⟨x,_,z,_,edge,_⟩ := p.moves.fork p.reflection
    exact empty x z edge

/-- An additional rule, independent of idempotence: each row identifies
exactly one target by sign. No numerical entry or permutation is specified. -/
def SingleNegative (H : Kernel Pt) :=
  ∀ x, ∃ y, ∀ z, H x z < 0 ↔ z = y

private theorem two_negatives {H : Kernel Pt} (h : SingleNegative H)
    {x y z : Pt} (p : H x y < 0) (q : H x z < 0) : y = z := by
  obtain ⟨v,hv⟩ := h x
  exact ((hv y).mp p).trans ((hv z).mp q).symm

theorem selected (H : Kernel Pt) :
    (PairComplete law H ∧ square sites H = H ∧ SingleNegative H) ↔ H = K := by
  constructor
  · rintro ⟨p,h,neg⟩
    obtain ⟨a,b,c,d,rfl,opt⟩ := (all_solutions H).mp ⟨p,h⟩
    rcases opt with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · funext x y
      unfold pattern K
      cases side x y <;> cases column x y <;> rfl
    · have bad := two_negatives neg (x := (false,Col.a)) (y := (true,Col.b))
        (z := (true,Col.c)) (by decide +kernel) (by decide +kernel)
      contradiction
    · have bad := two_negatives neg (x := (false,Col.a)) (y := (true,Col.b))
        (z := (true,Col.c)) (by decide +kernel) (by decide +kernel)
      contradiction
    · have bad := two_negatives neg (x := (false,Col.a)) (y := (false,Col.b))
        (z := (false,Col.c)) (by decide +kernel) (by decide +kernel)
      contradiction
  · rintro rfl
    exact ⟨pair_complete,reproduce,fun x => ⟨turn x,generated x⟩⟩

#print axioms selected
#print axioms equations
#print axioms bit
#print axioms modes
#print axioms classify
#print axioms entries
#print axioms sufficient
#print axioms all_solutions
#print axioms zero_options
#print axioms obstruction_all
end Concise.NativeIncidenceDiagram.SymmetryTest.Six
