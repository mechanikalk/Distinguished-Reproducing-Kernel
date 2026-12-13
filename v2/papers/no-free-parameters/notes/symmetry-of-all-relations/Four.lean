import PairOrbits

/-!
The four sites are two signed axes. The comparison is the projection
onto the sign contrasts, one per axis. Each block has rows ±(1/2,-1/2).
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Four
open NativeIncidencePlane (Origin Radial Grid Same AddPoint)
open LocalBook (Pressure)
abbrev Pt := Bool × Bool
def e : Pt := (false,false)
def f : Pt := (false,true)
def i : Pt := (true,false)
def turn (x : Pt) : Pt := (x.1,!x.2)
abbrev Q (x y : Pt) := x.1 ≠ y.1
def K (x y : Pt) : Rat := if x.1=y.1 then (if x.2=y.2 then 1/2 else -1/2) else 0
def law (g : Pt → Pt) := ∀ x y, Q x y ↔ Q (g x) (g y)

theorem marks : e ≠ f ∧ e ≠ i ∧ f ≠ i := by decide +kernel

theorem reads : ∀ x y, Q x y ↔ K x y = 0 := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem generated : ∀ x y, K x y < 0 ↔ y = turn x := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem entry (x y : Pt) :
    K x y = (if Q x y then 0 else (if x=y then 1/2 else -1/2)) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem exact_law (g : Pt → Pt) (p : Perm g) : law g ↔ Preserves K g := by
  constructor
  · intro h x y
    rw [entry,entry]
    by_cases q : Q x y
    · rw [if_pos q,if_pos ((h x y).mp q)]
    rw [if_neg q,if_neg (fun h' => q ((h x y).mpr h'))]
    by_cases t : x=y
    · rw [if_pos t,if_pos (congrArg g t)]
    · rw [if_neg t,if_neg (fun e' => t (p.inj e'))]
  · intro h x y
    exact (reads x y).trans ((iff_of_eq (congrArg (fun n => n=0) (h x y).symm)).trans
      (reads _ _).symm)

theorem twice : ∀ x, turn (turn x) = x := by
  rintro ⟨a,b⟩
  cases b <;> rfl

theorem datum : FullDatum law K Q turn := by
  have l : law turn := fun _ _ => Iff.rfl
  refine ⟨⟨e,e,by decide +kernel⟩,reads,exact_law,twice,⟨e,by decide +kernel⟩,
    (exact_law _ (perm_of_twice twice)).mp l,?_⟩
  intro g p h x
  apply Eq.symm
  apply (generated _ _).mp
  rw [(exact_law g p).mp h]
  exact (generated _ _).mpr rfl

def sites : List Pt := [(false,false),(false,true),(true,false),(true,true)]

theorem reproduce : Reproduces sites K := by
  refine ⟨by decide +kernel,?_,?_⟩
  · rintro ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · funext x y
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem box : Box Q := ⟨e,f,i,turn i,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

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

theorem fails_second (m : Pt) :
    ¬ (LeanPencils Q e f → ¬ Box Q ∧ PointTests Q e f m) :=
  fun h => (h grid).1 box

theorem no_pressure (m : Pt) : ¬ Pressure Q e f m := fun p => fails_second m p.2.1

theorem other_two (m : Pt) : (Fork Q → LeanPencils Q e f) ∧
    (¬ Box Q → PencilMoves Q e f ∧ Reflection Q e f m ∧ Projection Q e f) :=
  ⟨fun _ => grid,fun h => False.elim (h box)⟩

private theorem equal_iff : ∀ x y, K x y = 1/2 ↔ x=y := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem transport {x y z w : Pt} (h : K x y = K z w) :
    (x.1=y.1 ↔ z.1=w.1) ∧ (x=y ↔ z=w) := by
  have edge : Q x y ↔ Q z w := (reads _ _).trans
    ((iff_of_eq (congrArg (fun a => a=0) h)).trans (reads _ _).symm)
  have fst : x.1=y.1 ↔ z.1=w.1 := by
    have b (l r s t : Bool) : (l≠r ↔ s≠t) → (l=r ↔ s=t) := by
      cases l <;> cases r <;> cases s <;> cases t <;> decide +kernel
    exact b _ _ _ _ edge
  exact ⟨fst,(equal_iff _ _).symm.trans
    ((iff_of_eq (congrArg (fun a => a=1/2) h)).trans (equal_iff _ _))⟩

/-- Each axis has an independent sign swap. First match the axes and
then match the signs on each axis separately. -/
theorem complete_tuples : CompleteTuples law K := by
  intro I x y
  constructor
  · intro h
    obtain ⟨u,p,m⟩ := Six.bool_extend (fun j => (x j).1) (fun j => (y j).1)
      (fun j k => (transport (h j k)).1)
    have within (s : Bool) : ∃ v, Perm v ∧ ∀ j, (x j).1 = s → v (x j).2 = (y j).2 := by
      let A := {j : I // (x j).1 = s}
      have eq (j k : A) : (x j.val).2=(x k.val).2 ↔ (y j.val).2=(y k.val).2 := by
        have first := j.property.trans k.property.symm
        obtain ⟨f1,f2⟩ := transport (h j.val k.val)
        exact ⟨fun a => congrArg Prod.snd (f2.mp (Prod.ext first a)),
          fun a => congrArg Prod.snd (f2.mpr (Prod.ext (f1.mp first) a))⟩
      obtain ⟨v,q,n⟩ := Six.bool_extend (fun j : A => (x j.val).2) (fun j => (y j.val).2) eq
      exact ⟨v,q,fun j a => n ⟨j,a⟩⟩
    obtain ⟨l,pl,hl⟩ := within false
    obtain ⟨r,pr,hr⟩ := within true
    let v := fun s : Bool => if s then r else l
    have pv : ∀ s, Perm (v s) := by intro s; cases s; exact pl; exact pr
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
    · exact fun _ _ => ⟨fun ne a => ne (p.inj a),fun ne a => ne (congrArg u a)⟩
    · intro j
      apply Prod.ext (m j)
      change v (x j).1 (x j).2 = (y j).2
      cases s : (x j).1
      · exact hl j s
      · exact hr j s
  · rintro ⟨g,p,l,m⟩ j k
    rw [← m j,← m k]
    exact ((exact_law g p).mp l _ _).symm

#print axioms complete_tuples
#print axioms marks
#print axioms generated
#print axioms datum
#print axioms reproduce
#print axioms box
#print axioms grid
#print axioms fails_second
#print axioms no_pressure
#print axioms other_two
end Concise.NativeIncidenceDiagram.SymmetryTest.Four
