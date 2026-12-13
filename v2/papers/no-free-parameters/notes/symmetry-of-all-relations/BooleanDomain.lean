import JointResults

/-!
Admitting the Boolean table itself is stronger than reading the incidence
predicate from an admitted numerical kernel. The first two examples fail
this test. A projection on two groups of four points passes it.
-/
set_option genInjectivity false
set_option maxHeartbeats 10000000
namespace Concise.NativeIncidenceDiagram.SymmetryTest.BoolTest
open Joint

def indicator {X : Type} (H : Kernel X) : Kernel X :=
  fun x y => if H x y = 0 then 1 else 0

theorem six_rejected :
    ¬ supported (Six.canonical Six.K).rule Six.K (indicator Six.K) := by
  intro h
  have p := congrFun (congrFun h.1 (false,Six.Col.a)) (false,Six.Col.b)
  exact (by decide +kernel :
    (Six.canonical Six.K).rule Six.K (indicator Six.K) (false,Six.Col.a) (false,Six.Col.b) ≠
     indicator Six.K (false,Six.Col.a) (false,Six.Col.b)) p

theorem four_rejected :
    ¬ supported (product Four.sites (fun _ => 1)) Four.K (indicator Four.K) := by
  intro h
  have p := congrFun (congrFun h.1 Four.e) Four.i
  exact (by decide +kernel :
    product Four.sites (fun _ => 1) Four.K (indicator Four.K) Four.e Four.i ≠
    indicator Four.K Four.e Four.i) p

#print axioms six_rejected
#print axioms four_rejected

namespace Eight

abbrev Pt := Bool × Four.Pt
def e : Pt := (false,Four.e)
def f : Pt := (false,Four.f)
def i : Pt := (true,Four.e)
def turn (x : Pt) : Pt := (x.1,Four.turn x.2)
abbrev Q (x y : Pt) := x.1 ≠ y.1

/-- Orthogonal projection onto the complement of the contrast
(1,1,−1,−1) in each four-site block. -/
def K (x y : Pt) : Rat :=
  if x.1 = y.1 then Four.K x.2 y.2 + 1/4 else 0

def law (g : Pt → Pt) := ∀ x y,
  (x.1 = y.1 ↔ (g x).1 = (g y).1) ∧
  (x.1 = y.1 → (Four.Q x.2 y.2 ↔ Four.Q (g x).2 (g y).2))

def sites : List Pt := [(false,Four.e),(false,Four.f),(false,Four.i),
  (false,Four.turn Four.i),(true,Four.e),(true,Four.f),(true,Four.i),
  (true,Four.turn Four.i)]
def D := weighted sites K (fun _ => 1)
abbrev Z := indicator K

private theorem block_nonzero (x y : Four.Pt) : Four.K x y + 1/4 ≠ 0 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem reads (x y : Pt) : Q x y ↔ K x y = 0 := by
  unfold Q K
  split
  · next h => exact iff_of_false (fun ne => ne h) (block_nonzero _ _)
  · next h => exact iff_of_true h rfl

private theorem block_eq {x y z w : Pt} (eq : K x y = K z w) :
    (x.1=y.1 ↔ z.1=w.1) ∧ (x.1=y.1 → Four.K x.2 y.2 = Four.K z.2 w.2) := by
  have fst : x.1=y.1 ↔ z.1=w.1 := by
    have h := (reads x y).trans ((iff_of_eq (congrArg (fun a => a=0) eq)).trans (reads z w).symm)
    unfold Q at h
    grind only
  refine ⟨fst,fun h => ?_⟩
  unfold K at eq
  rw [if_pos h,if_pos (fst.mp h)] at eq
  grind only

theorem exact_law (g : Pt → Pt) (p : Perm g) : law g ↔ Preserves K g := by
  constructor
  · intro h x y
    have same := (h x y).1
    by_cases b : x.1=y.1
    · unfold K
      rw [if_pos b,if_pos (same.mp b)]
      have edge := (h x y).2 b
      have diag : x.2=y.2 ↔ (g x).2=(g y).2 :=
        ⟨fun eq => congrArg Prod.snd (congrArg g (Prod.ext b eq)),
          fun eq => congrArg Prod.snd (p.inj (Prod.ext (same.mp b) eq))⟩
      have four (u v : Four.Pt) :
          Four.K u v = (if Four.Q u v then 0 else if u=v then 1/2 else -1/2) := by
        rcases u with ⟨a,b⟩
        rcases v with ⟨c,d⟩
        cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
      rw [four,four x.2 y.2]
      simp only [edge,diag]
    · unfold K
      rw [if_neg b,if_neg (fun p => b (same.mpr p))]
  · intro h x y
    obtain ⟨s,k⟩ := block_eq (h x y).symm
    exact ⟨s,fun b => (Four.reads _ _).trans
      ((iff_of_eq (congrArg (fun a => a=0) (k b))).trans (Four.reads _ _).symm)⟩

theorem generated : ∀ x y, K x y < 0 ↔ y = turn x := by
  rintro ⟨a,b,c⟩ ⟨d,f,g⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases g <;> decide +kernel

theorem symmetric (x y : Pt) : K x y = K y x := by
  unfold K
  rw [Four.symmetric x.2 y.2]
  by_cases h : x.1=y.1
  · rw [if_pos h,if_pos h.symm]
  · rw [if_neg h,if_neg (Ne.symm h)]

theorem recognizes : Joint.Recognizes K := by
  rintro ⟨a,b,c⟩ ⟨d,f,g⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases g <;> decide +kernel

theorem datum : FullDatum law K Q turn := by
  have l : law turn := fun _ _ => ⟨Iff.rfl,fun _ => Iff.rfl⟩
  have tw : ∀ x, turn (turn x) = x := fun x => Prod.ext rfl (Four.twice x.2)
  refine ⟨⟨e,e,by decide +kernel⟩,reads,exact_law,tw,⟨e,by decide +kernel⟩,
    (exact_law _ (perm_of_twice tw)).mp l,?_⟩
  intro g p h x
  apply Eq.symm
  apply (generated _ _).mp
  rw [(exact_law g p).mp h]
  exact (generated _ _).mpr rfl

/-- Match the two blocks, then use the four-site theorem independently
inside each block. The same permutation works on the whole tuple. -/
theorem complete_tuples : CompleteTuples law K := by
  intro I x y
  constructor
  · intro h
    obtain ⟨u,p,m⟩ := Six.bool_extend (fun j => (x j).1) (fun j => (y j).1)
      (fun j k => (block_eq (h j k)).1)
    have within (s : Bool) : ∃ v, Perm v ∧ Four.law v ∧
        ∀ j, (x j).1 = s → v (x j).2 = (y j).2 := by
      let A := {j : I // (x j).1 = s}
      have eq (j k : A) :
          Four.K (x j.val).2 (x k.val).2 = Four.K (y j.val).2 (y k.val).2 :=
        (block_eq (h j.val k.val)).2 (j.property.trans k.property.symm)
      obtain ⟨v,q,t,n⟩ := (Four.complete_tuples A (fun j => (x j.val).2)
        (fun j => (y j.val).2)).mp eq
      exact ⟨v,q,t,fun j a => n ⟨j,a⟩⟩
    obtain ⟨l,pl,tl,hl⟩ := within false
    obtain ⟨r,pr,tr,hr⟩ := within true
    let v := fun s : Bool => if s then r else l
    have pv : ∀ s, Perm (v s) := by intro s; cases s; exact pl; exact pr
    have tv : ∀ s, Four.law (v s) := by intro s; cases s; exact tl; exact tr
    let g := fun a : Pt => (u a.1,v a.1 a.2)
    refine ⟨g,⟨?_,?_⟩,?_,?_⟩
    · rintro ⟨s,a⟩ ⟨t,b⟩ same
      have st : s=t := p.inj (congrArg Prod.fst same)
      subst t
      exact Prod.ext rfl ((pv s).inj (congrArg Prod.snd same))
    · rintro ⟨s,a⟩
      obtain ⟨t,rfl⟩ := p.onto s
      obtain ⟨b,rfl⟩ := (pv t).onto a
      exact ⟨(t,b),rfl⟩
    · intro a b
      refine ⟨⟨congrArg u,fun h => p.inj h⟩,fun h => ?_⟩
      change Four.Q a.2 b.2 ↔ Four.Q (v a.1 a.2) (v b.1 b.2)
      rw [h]
      exact tv _ _ _
    · intro j
      apply Prod.ext (m j)
      change v (x j).1 (x j).2 = (y j).2
      cases s : (x j).1
      · exact hl j s
      · exact hr j s
  · rintro ⟨g,p,l,m⟩ j k
    rw [← m j,← m k]
    exact ((exact_law g p).mp l _ _).symm

theorem reproduce : Reproduces sites K := by
  refine ⟨by decide +kernel,?_,?_⟩
  · rintro ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide +kernel
  · funext x y
    rcases x with ⟨a,b,c⟩
    rcases y with ⟨d,f,g⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases g <;> decide +kernel

theorem associative (A B C : Kernel Pt) :
    D.rule (D.rule A B) C = D.rule A (D.rule B C) := by
  funext x y
  simp [D,weighted,product,sites,List.sum_cons]
  grind only

theorem passes : JointTest law Q turn sites D :=
  jointTest_of_square datum complete_tuples recognizes generated symmetric reproduce associative

theorem row_sum (x : Pt) : (sites.map (K x)).sum = 1 := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem indicator_supported : supported D.rule K Z := by
  constructor <;> funext x y <;> rcases x with ⟨a,b,c⟩ <;> rcases y with ⟨d,f,g⟩ <;>
    cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases g <;> decide +kernel

theorem indicator_reads (x y : Pt) : Z x y = 1 ↔ Q x y := by
  unfold Z indicator
  rw [reads]
  split <;> grind only

theorem marks : e ≠ f ∧ e ≠ i ∧ f ≠ i := by decide +kernel
theorem box : Box Q :=
  ⟨e,f,i,turn i,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem no_pressure (a b c : Pt) : ¬ LocalBook.Pressure Q a b c :=
  fun h => h.no_box box


open NativeIncidencePlane (Origin Radial Grid Same AddPoint)
private theorem side {r x y : Pt} (h : Same Q r x y) : x.1=y.1 := by
  have test := h r (.inl rfl)
  have split (a b c : Bool) : (a≠c ↔ b≠c) → a=b := by
    cases a <;> cases b <;> cases c <;> decide +kernel
  exact split _ _ r.1 test

private theorem same {r x y : Pt} (h : x.1 = y.1) : Same Q r x y := by
  intro w _
  unfold Q
  rw [h]

private theorem no_origin (x : Pt) : ¬ Origin Q x := by
  intro h
  exact h (!x.1,x.2) (show x.1 ≠ !x.1 from by cases x.1 <;> decide +kernel)

private theorem row (x : Pt) : ∃ r, Radial Q e r ∧ r.1=x.1 := by
  rcases x with ⟨s,t⟩
  cases s
  · exact ⟨e,.inl rfl,rfl⟩
  · refine ⟨(true,t),.inr ?_,rfl⟩
    rintro ⟨⟨b,c⟩,a,d⟩
    cases b
    · exact a rfl
    · exact d rfl

private theorem added {x y z : Pt} (h : AddPoint Q e f x y z) : x.1=z.1 := by
  obtain ⟨_,_,_,_,_,_,gx,_,⟨_,_,_,g,_,match'⟩,_,gz⟩ := h
  exact (side gx.2.2.1).symm.trans ((side g.2.2.1).trans
    ((side match').trans (side gz.2.2.1)))

/-- This is the actual grid predicate. It does not require an origin.
The clauses conditional on an origin are vacuous in this model. -/
theorem grid : LeanPencils Q e f := by
  constructor
  · intro x
    obtain ⟨r,rad,eq⟩ := row x
    exact ⟨r,r,rad,rad,same eq,e,r,⟨same rfl,same rfl⟩,rad,same rfl,same eq.symm⟩
  · exact fun _ o _ ho => False.elim (no_origin o ho)
  · exact fun _ _ _ h => Ne.symm h
  · intro _ _ _ _ _ _ _ _ _ _ _ _ h
    rcases h with b|c|d
    · exact False.elim (no_origin _ b)
    · exact False.elim (no_origin _ c)
    · exact False.elim (no_origin _ d)
  · intro y x z w u v a _ hit _ _ _ add
    exact fun eq => hit ((added add).trans eq)


theorem fails_second : ¬ Second Q e f i := fun h => (h grid).1 box

theorem boolean_obstruction :
    JointTest law Q turn sites D ∧ supported D.rule K Z ∧
    (∀ x y, Z x y = 1 ↔ Q x y) ∧ LeanPencils Q e f ∧ Box Q ∧
    ¬ Second Q e f i ∧ ∀ x y z, ¬ LocalBook.Pressure Q x y z :=
  ⟨passes,indicator_supported,indicator_reads,grid,box,fails_second,no_pressure⟩

#print axioms reads
#print axioms generated
#print axioms symmetric
#print axioms recognizes
#print axioms datum
#print axioms complete_tuples
#print axioms reproduce
#print axioms associative
#print axioms passes
#print axioms row_sum
#print axioms indicator_supported
#print axioms indicator_reads
#print axioms marks
#print axioms box
#print axioms no_pressure
#print axioms grid
#print axioms fails_second
#print axioms boolean_obstruction
end Eight

variable {X : Type} {xs : List X} {H : Kernel X} {w : Mass X}

/-- If the equality test is an admissible operator, it can be multiplied
by K without changing. That already forces K to vanish off the diagonal. -/
theorem equality_diagonal (enum : Enumeration xs) (r : Joint.Recognizes H)
    (h : supported (product xs w) H (tag H)) (x y : X) :
    H x y * w y = tag H x y :=
  (right_tag enum r w H x y).symm.trans (congrFun (congrFun h.1 x) y)

/-- This holds even if no other tables are required to belong to the domain.
Every off-diagonal comparison would be an incidence. An empty row would
force just one site, precluding the fork. -/
theorem equality_excludes_geometry (enum : Enumeration xs) (r : Joint.Recognizes H)
    (pos : ∀ x, 0 < w x) (h : supported (product xs w) H (tag H))
    (e f i : X) : ¬ LocalBook.Pressure (fun x y => H x y = 0) e f i := by
  intro geo
  obtain ⟨o,empty⟩ := geo.reflection.origin
  have unique (x : X) : o = x := by
    apply Classical.byContradiction
    intro ne
    have a := equality_diagonal enum r h o x
    have diff : H o x ≠ H o o := fun eq => ne ((r o x).mp eq)
    simp [tag,diff] at a
    apply empty x
    have p := pos x
    grind only
  obtain ⟨x,y,_,ne,_,_⟩ := geo.moves.fork geo.reflection
  exact ne ((unique x).symm.trans (unique y))

#print axioms equality_diagonal
#print axioms equality_excludes_geometry
end Concise.NativeIncidenceDiagram.SymmetryTest.BoolTest
