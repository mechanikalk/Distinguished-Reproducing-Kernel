import ReturnNormEntry


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A : (X → X → Prop) → (X → X → Prop) → Prop} {S : X → Prop}
variable {T P R : X → X → Prop}


/-- A shift has a predecessor at the reference. Its only positive test
    concerns the input and output of each edge. -/
def sy_shift_base (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  ∃ a, Generation.Parallel Q M ∧ M a o ∧ Q a e ∧ M o e ∧
    ∀ x y, M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t

/-- A turn lands on the axis itself. The walk acts on the second
    argument of an incidence pair, so the reference test can decide
    any column before reciprocity has been recovered. -/
def sy_shift_paths (Q : X → X → Prop) (e o : X)
    (A : (X → X → Prop) → (X → X → Prop) → Prop) :=
  (∀ a, Radial Q e a → a=o ∨ ∃ M N S, A M N ∧ sc_pair Q N M ∧
    ge_walk Q e M S a ∧ S a ∧ ∀ x, S x → Radial Q a x) ∧
  ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Radial Q e y ∧ A D D

/-- Joint compatibility of the quiet rows and the selected actions. -/
def sy_shift_edges (Q : X → X → Prop) (e : X) (P : X → X → Prop)
    (A : (X → X → Prop) → (X → X → Prop) → Prop) :=
  (∀ t, sx_quiet Q e t → (∃ x, Q x t) → ∃ u v, P u v ∧ Q u t ∧ Q v t) ∧
  ∀ D T, A D T → (sc_pair Q D T ∨ (Bridge Q Q D ∧ T=D)) →
    nr_axis_cross Q (fun M N => A M N ∧ sc_pair Q M N) D T

theorem sy_shift_unpack (sym : ∀ x y, Q x y → Q y x) (base : sy_shift_base Q e o P)
    (paths : sy_shift_paths Q e o A) (h : sy_shift_edges Q e P A) :
    ge_shift Q e o ∧ nr_axis_test Q e o (fun M N => A M N ∧ sc_pair Q M N) ∧
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧
      nr_axis_cross Q (fun M N => A M N ∧ sc_pair Q M N) D D := by
  obtain ⟨a,m,ao,ae,oe,alt⟩ := base
  refine ⟨⟨P,a,m,ao,ae,oe,h.1,alt⟩,?_,?_⟩
  · intro t rt
    rcases paths.1 t rt with eq|⟨M,N,S,mn,p,w⟩
    · exact .inl eq
    have p := sc_swap sym p
    exact .inr ⟨M,N,S,⟨mn,p⟩,p,h.2 M N mn (.inl p),w⟩
  intro x
  obtain ⟨y,D,d,xy,ey,a'⟩ := paths.2 x
  exact ⟨y,D,d,xy,⟨y,ey,fun _ => Iff.rfl⟩,h.2 D D a' (.inr ⟨d,rfl⟩)⟩

/-- Only joint non-refutability is used. Isolation is a negative
    conclusion. The shift alternative then decides the reference row. -/
theorem sy_shift_decide (s : ¬ ¬ (∀ x y, Q x y → Q y x)) (neq : e≠o)
    (base : sy_shift_base Q e o P) (paths : sy_shift_paths Q e o A)
    (h : ¬ ¬ sy_shift_edges Q e P A) (x t : X) : Q x t ∨ ¬ Q x t := by
  have zero : Origin Q o := by
    intro b ob
    exact s fun sym => h fun pos => (nr_axis_marked.mp ⟨sym,_,neq,sy_shift_unpack sym base paths pos⟩).1.2.1 b ob
  obtain ⟨a,m,ao,ae,_,alt⟩ := base
  have live : ¬ Origin Q e := fun u => s fun sym => u a (sym a e ae)
  have check (v : X) : Q v e ∨ ¬ Q v e := by
    obtain ⟨w,vw⟩ := m.total v
    rcases alt v w vw with ve|⟨b,rb,wb⟩
    · exact .inl ve
    exact .inr fun ve => s fun sym => zero b (((m.compare live vw ao).mp (rb_shift_meet sym ve ae) b rb).mp wb)
  obtain ⟨c,D,d,tc,r,_⟩ := paths.2 t
  obtain ⟨u,xu⟩ := d.left x
  rcases paths.1 c r with eq|⟨M,N,S,_,p,w,_⟩
  · subst c
    exact .inr fun xt => s fun sym => zero _ (sym _ _ ((d.edge xu tc).mp xt))
  have trace : ∃ W, sc_run Q e S W ∧ W M e c := by
    apply w (fun B b => ∃ W, sc_run Q e B W ∧ W M e b)
    · intro z ez
      exact ⟨_,sc_first Q e,ez⟩
    rintro B i j ⟨W,k,ei⟩ ij
    exact ⟨fun T => Chain (W T) T,fun _ start step => step _ _ (k _ start step),i,ei,ij⟩
  obtain ⟨_,run,ec⟩ := trace
  have act := sc_pair_run run p
  obtain ⟨i,iu⟩ := act.1.2.1 u
  have eq := (d.edge xu tc).trans (act.2.2 iu ec).symm
  exact (check i).imp eq.mpr (fun ne xt => ne (eq.mp xt))

/-- Every tested crossing works at every incident pair. The proof
    decides the endpoint comparison and rules out its negative by
    replaying the seed calculation inside the refutation. -/
theorem sy_shift_all (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (base : sy_shift_base Q e o P) (paths : sy_shift_paths Q e o A)
    (h : ¬ ¬ sy_shift_edges Q e P A) (sel : A D T)
    (kind : sc_pair Q D T ∨ (Bridge Q Q D ∧ T=D))
    (seed : A M N) (m : sc_pair Q M N)
    (xy : Q x y) (xz : M x z) (zv : D z v) (yw : T y w) (wt : N w t) : Q v t := by
  apply (sy_shift_decide (fun no => no sym) neq base paths h v t).resolve_right
  intro no
  apply h
  intro pos
  obtain ⟨sh,test,_⟩ := sy_shift_unpack sym base paths pos
  have properties :
      (∀ y, ∃ x, T x y) ∧
      (∀ {x y u v}, D x u → T y v → (Q x y ↔ Q u v)) ∧
      sc_pair Q (ir_push (Reverse D) M) (ir_push (Reverse T) N) := by
    rcases kind with p|⟨d,rfl⟩
    · exact ⟨p.2.1.2.1,p.2.2,nr_axis_pair p m⟩
    exact ⟨d.right,d.edge,ir_pair d.flip m⟩
  obtain ⟨onto,edge,p⟩ := properties
  obtain ⟨u,ut⟩ := onto t
  obtain ⟨b,xb⟩ := p.1.1 x
  have row := nr_axis_seed sym neq sh test edge onto (pos.2 _ _ sel kind) ⟨seed,m⟩ m p xz xb
  have yu : ir_push (Reverse T) N y u := ⟨w,t,yw,ut,wt⟩
  exact no ((edge zv ut).mp ((row u).mpr ((p.2.2 xb yu).mp xy)))

/-- Non-refutability of the joint test suffices to construct actual
    witnesses, with the original shift and the original actions. -/
theorem sy_shift_extract (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (base : sy_shift_base Q e o P) (paths : sy_shift_paths Q e o A)
    (h : ¬ ¬ sy_shift_edges Q e P A) : sy_shift_edges Q e P A := by
  have decide := sy_shift_decide (fun no => no sym) neq base paths h
  obtain ⟨a,p,_,ae,_,_⟩ := id base
  constructor
  · rintro t q ⟨x,xt⟩
    obtain ⟨y,xy⟩ := p.total x
    refine ⟨x,y,xy,xt,(decide y t).resolve_right ?_⟩
    intro no
    exact h fun pos => no ((rb_shift_row sym p (pos.1 _ q) xy).mp xt)
  rintro D T sel kind M N ⟨seed,m⟩
  have left : (∀ x, ∃ y, D x y) ∧ ∀ x, ∃ y, T x y := by
    rcases kind with pair|⟨d,rfl⟩
    · exact ⟨pair.1.1,pair.2.1.1⟩
    exact ⟨d.left,d.left⟩
  obtain ⟨z,ez⟩ := m.1.1 e
  obtain ⟨v,zv⟩ := left.1 z
  obtain ⟨w,aw⟩ := left.2 a
  obtain ⟨t,wt⟩ := m.2.1.1 w
  have ea := sym _ _ ae
  exact ⟨e,a,z,v,w,t,ea,ez,zv,aw,wt,
    sy_shift_all sym neq base paths h sel kind seed m ea ez zv aw wt⟩

/-- Relative to the positive paths and the base shift, the joint
    return of transposed, quiet and crossed edges is stable. -/
theorem sy_shift_stable (neq : e≠o) (base : sy_shift_base Q e o P)
    (paths : sy_shift_paths Q e o A) :
    (¬ ¬ ((∀ x y, Q x y → Q y x) ∧ sy_shift_edges Q e P A)) ↔
    ((∀ x y, Q x y → Q y x) ∧ sy_shift_edges Q e P A) := by
  refine ⟨?_,fun pos no => no pos⟩
  intro joint
  have s : ¬ ¬ (∀ x y, Q x y → Q y x) := fun no => joint fun p => no p.1
  have h : ¬ ¬ sy_shift_edges Q e P A := fun no => joint fun p => no p.2
  have sym : ∀ x y, Q x y → Q y x :=
    fun x y xy => (sy_shift_decide s neq base paths h y x).resolve_right
      (fun no => s fun r => no (r x y xy))
  exact ⟨sym,sy_shift_extract sym neq base paths h⟩

def sy_shift_datum (Q : X → X → Prop) :=
  ∃ e o P A, e≠o ∧ sy_shift_base Q e o P ∧ sy_shift_paths Q e o A ∧
    ¬ ¬ ((∀ x y, Q x y → Q y x) ∧ sy_shift_edges Q e P A)

theorem sy_shift_marked :
    (∃ P A, e≠o ∧ sy_shift_base Q e o P ∧ sy_shift_paths Q e o A ∧
      ¬ ¬ ((∀ x y, Q x y → Q y x) ∧ sy_shift_edges Q e P A)) ↔
    ir_base Q e o ∧ sc_cycle Q e o := by
  constructor
  · rintro ⟨P,A,neq,base,paths,h⟩
    obtain ⟨sym,pos⟩ := (sy_shift_stable neq base paths).mp h
    exact nr_axis_marked.mp ⟨sym,_,neq,sy_shift_unpack sym base paths pos⟩
  intro good
  obtain ⟨sym,neq,⟨P,a,p,ao,ae,oe,q,alt⟩,axis,turn⟩ := ge_marked.mpr good
  refine ⟨P,ge_cross Q e,neq,⟨a,p,ao,ae,oe,alt⟩,⟨?_,?_⟩,?_⟩
  · intro x rx
    rcases axis x rx with eq|⟨M,N,S,m,sel,w⟩
    · exact .inl eq
    exact .inr ⟨M,N,S,sel,sc_swap sym m,w⟩
  · intro x
    obtain ⟨y,D,d,xy,al,cr⟩ := turn x
    exact ⟨y,D,d,xy,ge_aligned (fun z => z _ (sym _ _ ae)) neq axis al,cr⟩
  exact fun no => no ⟨sym,q,fun _ _ sel _ M N m => ⟨e,sel M N m.2⟩⟩

theorem sy_shift_equiv : sy_shift_datum Q ↔ ir_datum Q := by
  constructor
  · rintro ⟨e,o,h⟩
    exact ⟨e,o,sy_shift_marked.mp h⟩
  rintro ⟨e,o,h⟩
  exact ⟨e,o,sy_shift_marked.mpr h⟩

theorem sy_shift_binary :
    sy_shift_datum Q ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e) :=
  sy_shift_equiv.trans dc_binary

#print axioms sy_shift_base
#print axioms sy_shift_paths
#print axioms sy_shift_edges
#print axioms sy_shift_unpack
#print axioms sy_shift_decide
#print axioms sy_shift_all
#print axioms sy_shift_extract
#print axioms sy_shift_stable
#print axioms sy_shift_datum
#print axioms sy_shift_marked
#print axioms sy_shift_equiv
#print axioms sy_shift_binary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
