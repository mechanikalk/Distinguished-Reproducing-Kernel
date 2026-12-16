import thermal.ReturnDiagonal
import thermal.ReturnBudget
/-! Finite collections are taken up to pointwise equivalence. Every value of
the compact comparison is axial. This lets us test for repetitions while
collecting all outputs, without classical choice or propositional extensionality. -/

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

variable {S T : X → Prop}

def Listed (S : X → Prop) := ∃ U, FiniteSites U ∧ ∀ x, S x ↔ U x

theorem replace (fs : Listed S) (eq : ∀ x, T x ↔ S x) : Listed T := by
  obtain ⟨U,fu,h⟩ := fs
  exact ⟨U,fu,fun x => (eq x).trans (h x)⟩

theorem test_label (p : Spine Q e f o) (rz : Radial Q e z) (x : X) : x=z ∨ x≠z := by
  obtain ⟨a,b,g⟩ := p.cover x
  have equal (h : x=z) : a=z ∧ b=o :=
    p.incidence.coords p.moves g (p.row_zero rz) (fun _ => h ▸ Iff.rfl)
  rcases axis_split p g.1 rz with ha|ha
  · rcases axis_split p g.2.1 (zero_axis p.origin) with hb|hb
    · subst a
      subst b
      exact .inl (p.axis rz (p.labels g (p.row_zero rz)))
    exact .inr (fun h => hb (equal h).2)
  exact .inr (fun h => ha (equal h).1)

theorem add_label (p : Spine Q e f o) (rz : Radial Q e z) (fs : Listed S) :
    Listed (fun x => S x ∨ x=z) := by
  obtain ⟨U,fu,h⟩ := fs
  rcases fu.find (fun x => x=z) (fun x _ => test_label p rz x) with ⟨_,hu,rfl⟩|no
  · exact ⟨U,fu,fun x => ⟨fun v => v.elim (h x).mp (fun hx => hx.symm ▸ hu),
      fun v => .inl ((h x).mpr v)⟩⟩
  exact ⟨_,fu.insert (fun hz => no z hz rfl),
    fun x => ⟨fun v => v.imp (h x).mp id,fun v => v.imp (h x).mpr id⟩⟩

/-- Collect outputs for every argument without choosing a function. -/
theorem collect (R : X → X → Prop) (fs : Listed S) (ft : Listed T)
    (one : ∀ x, ∀ B : X → Prop, Listed B → Listed (fun z => B z ∨ R x z)) :
    Listed (fun z => T z ∨ ∃ x, S x ∧ R x z) := by
  obtain ⟨U,fu,h⟩ := fs
  have all : Listed (fun z => T z ∨ ∃ x, U x ∧ R x z) := by
    refine fu (fun V => Listed (fun z => T z ∨ ∃ x, V x ∧ R x z)) ?_ ?_
    · apply replace ft
      intro z
      exact ⟨fun v => v.elim id (fun g => g.elim fun _ c => c.1.elim),Or.inl⟩
    intro V a ih _
    apply replace (one a _ ih)
    intro z
    constructor
    · rintro (tz|⟨x,vx|rfl,r⟩)
      · exact .inl (.inl tz)
      · exact .inl (.inr ⟨x,vx,r⟩)
      exact .inr r
    rintro ((tz|⟨x,vx,r⟩)|r)
    · exact .inl tz
    · exact .inr ⟨x,.inl vx,r⟩
    exact .inr ⟨a,.inr rfl,r⟩
  apply replace all
  intro z
  constructor
  · rintro (tz|⟨x,sx,r⟩)
    · exact .inl tz
    exact .inr ⟨x,(h x).mp sx,r⟩
  rintro (tz|⟨x,ux,r⟩)
  · exact .inl tz
  exact .inr ⟨x,(h x).mpr ux,r⟩

theorem finite_next (law : Repeat.Law K e f o) (fs : Listed S) :
    Listed (Step K S) := by
  have eq : Equivalent (Links K) (Links K) := fun _ _ => Iff.rfl
  have q := Binary.reflect eq law
  have g := q.1.geometry
  have p := g.spine
  have ab : Abelian (Links K) e f := (Binary.select _ q).2.2.1
  have ag := (Binary.unique q).mp ⟨eq,law⟩
  have row (x : X) (B : X → Prop) (fb : Listed B) :
      Listed (fun z => B z ∨ ∃ y, S y ∧ K x y z) := by
    apply collect (K x) fs fb
    intro y C fc
    obtain ⟨u,ru,d,only⟩ := Polar.dual_value p g.anchor ab true x y
    apply replace (add_label p ru fc)
    intro z
    exact ⟨fun v => v.imp id (fun k => only _ ((ag _ _ _).mp k)),
      fun v => v.imp id (fun (h : z=u) => h.symm ▸ (ag x y u).mpr d)⟩
  apply replace (collect (fun x z => ∃ y, S y ∧ K x y z) fs fs row)
  intro z
  constructor
  · rintro (sz|⟨x,y,sx,sy,k⟩)
    · exact .inl sz
    exact .inr ⟨x,sx,y,sy,k⟩
  rintro (sz|⟨x,sx,y,sy,k⟩)
  · exact .inl sz
  exact .inr ⟨x,y,sx,sy,k⟩

/-- Every finite nonempty collection has a genuinely new diagonal value.
    Even the second readout at that value differs from all old diagonal
    readouts. An arbitrary returned graph in exact agreement gives the same result. -/
theorem finite_return (law : Repeat.Law K e f o) (ag : Agree K L)
    (fs : Listed S) (inh : ∃ x, S x) :
    Listed (Step K S) ∧
    (∀ x y z, S x → S y → S z → (Seen L (Step K S) x y z ↔ Seen K S x y z)) ∧
    ∃ x y z, S x ∧ ¬ S y ∧ Seen K (Step K S) x x y ∧
      Seen L (Step K S) x x y ∧ L y y z ∧ (∀ t, S t → ¬ L t t z) := by
  refine ⟨finite_next law fs,?_,?_⟩
  · intro x y z sx sy sz
    exact ⟨fun h => ⟨sx,sy,sz,(ag _ _ _).mpr h.2.2.2⟩,
      fun h => ⟨.inl sx,.inl sy,.inl sz,(ag _ _ _).mp h.2.2.2⟩⟩
  obtain ⟨U,fu,h⟩ := fs
  obtain ⟨a,sa⟩ := inh
  obtain ⟨x,y,z,ux,k,d,miss,ny⟩ := separates law fu ⟨a,(h _).mp sa⟩
  have sx := (h _).mpr ux
  have sy : Step K S y := .inr ⟨x,x,sx,sx,k⟩
  exact ⟨x,y,z,sx,fun v => ny ((h _).mp v),⟨.inl sx,.inl sx,sy,k⟩,
    ⟨.inl sx,.inl sx,sy,(ag _ _ _).mp k⟩,(ag _ _ _).mp d,
    fun t st g => miss _ ((h _).mp st) ((ag _ _ _).mpr g)⟩

theorem finite_stages (law : Repeat.Law K e f o) (n : Nat) : Listed (Stage K n) := by
  induction n with
  | zero =>
    have init := (starts law).1
    exact ⟨_,FiniteSites.empty.insert (x:=o) (fun f => f),
      fun x => ⟨fun v => .inr ((init x).mp v),fun v => (init x).mpr (v.elim False.elim id)⟩⟩
  | succ _ ih => exact finite_next law ih

theorem cannot_close (law : Repeat.Law K e f o) (inh : ∃ x, S x)
    (closed : ∀ x y z, S x → S y → K x y z → S z) : ¬ Listed S := by
  intro fs
  obtain ⟨_,_,x,y,_,sx,ny,k,_⟩ := finite_return law ((Repeat.criterion K).mp law).2.2 fs inh
  exact ny (closed x x y sx sx k.2.2.2)

/-- Finite growth follows from the proper contact test. No selection
    of an initial point, time parameter or initial set enters the test. -/
theorem universal (h : Contact.Test Q e f ∧ (¬ ∀ x y, Q x y)) :
    let K := Dual Q e true
    Agree K (Common.Shared K e) ∧
    ∀ S : X → Prop, Listed S → (∃ x, S x) →
      Listed (Step K S) ∧ (∀ x, S x → Step K S x) ∧
      (∀ x y z, S x → S y → S z → (Seen (Common.Shared K e) (Step K S) x y z ↔ Seen K S x y z)) ∧
      ∃ x y, S x ∧ ¬ S y ∧ K x x y ∧ Common.Shared K e x x y ∧
        ∀ T : X → Prop, (∀ a b c, S a → S b → K a b c → T c) → T y := by
  intro K
  obtain ⟨_,b⟩ := Contact.recover h.1 h.2
  have law := (Binary.recover b).2
  have ag := ((Repeat.criterion K).mp law).2.2
  refine ⟨ag,?_⟩
  intro S fs inh
  obtain ⟨next,old,x,y,_,sx,ny,k,l,_⟩ := finite_return law ag fs inh
  exact ⟨next,fun _ => Or.inl,old,x,y,sx,ny,k.2.2.2,l.2.2.2,
    fun _ out => out x x y sx sx k.2.2.2⟩

#print axioms Listed
#print axioms replace
#print axioms test_label
#print axioms add_label
#print axioms collect
#print axioms finite_next
#print axioms finite_return
#print axioms finite_stages
#print axioms cannot_close
#print axioms universal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth
