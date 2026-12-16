import ReturnGeoCross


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

variable {U V : X → X → Prop} {S : X → Prop}


/-- The old two-target rule entails commutation of all paired actions.
    No choice of representatives of a repeated row is needed. -/
theorem ge_prior (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (live : ¬ Origin Q e) (loc : rb_local Q e o)
    (m : sc_pair Q M N) (p : sc_pair Q U V) (ea : M e a) (eb : U e b)
    (by' : M b y) (az : U a z) : SameRow Q y z := by
  have neq : e≠o := fun eq => live (eq.symm ▸ zero)
  have r : ∀ x, Aligned Q e x → Radial Q e x := fun _ => rb_shift_aligned live neq loc
  have ax : ∀ x, Radial Q e x → x=o ∨ ∃ A B, sc_pair Q A B ∧ A e x :=
    fun _ => rb_shift_partner live loc
  obtain ⟨f,nf,q⟩ := rb_shift_quiet live neq loc
  have out := ge_off sym nf q
  rcases loc a b (r a (m.1.aligned ea)) (r b (p.1.aligned eb)) with eq|eq|⟨_,_,_,_,_,t,j,l,eb',at',w,_,_⟩
  · subst a
    exact (live ((sc_origin m ea).mpr zero)).elim
  · subst b
    exact (live ((sc_origin p eb).mpr zero)).elim
  obtain ⟨_,run,ea',bt⟩ := rb_trace w
  have yt := ge_determined sym ax r out m (sc_pair_run run j) ea ea'
    (fun _ => Iff.rfl) by' bt
  have zt := ge_determined sym ax r out p l eb eb' (fun _ => Iff.rfl) az at'
  exact fun x => (yt x).trans (zt x).symm

theorem ge_pair_cross (ex : Q e x)
    (agree : ∀ {A B C D : X → X → Prop} {a b y z : X}, sc_pair Q A B → sc_pair Q C D →
      A e a → C e b → A b y → C a z → SameRow Q y z)
    (m : sc_pair Q M N) : ge_cross Q e M N := by
  intro U V p
  obtain ⟨a,ea⟩ := m.1.1 e
  obtain ⟨b,eb⟩ := p.1.1 e
  obtain ⟨y,by'⟩ := m.1.1 b
  obtain ⟨z,az⟩ := p.1.1 a
  obtain ⟨w,xw⟩ := m.2.1.1 x
  obtain ⟨t,wt⟩ := p.2.1.1 w
  exact ⟨x,b,y,w,t,ex,eb,by',xw,wt,
    ((agree m p ea eb by' az) t).mpr ((p.2.2 az wt).mp ((m.2.2 ea xw).mp ex))⟩

theorem ge_preaxis (ex : Q e x) (loc : rb_local Q e o)
    (agree : ∀ {A B C D : X → X → Prop} {a b y z : X}, sc_pair Q A B → sc_pair Q C D →
      A e a → C e b → A b y → C a z → SameRow Q y z) : ge_axis Q e o := by
  intro a ra
  rcases loc a a ra ra with eq|eq|⟨M,N,_,_,S,_,m,_,_,_,w,sa,ret⟩
  · exact .inl eq
  · exact .inl eq
  exact .inr ⟨M,N,S,m,ge_pair_cross ex agree m,ge_walk_of w,sa,ret⟩

theorem ge_axis_of (g : ir_base Q e o) (c : sc_cycle Q e o) : ge_axis Q e o := by
  obtain ⟨_,_,_,_,xe,_⟩ := (rb_conditions g c).2.1
  have loc := rb_local_of g c
  exact ge_preaxis (g.1 _ _ xe) loc (ge_prior g.1 g.2.1 (sc_live g.1 g.2.2.1) loc)

#print axioms ge_prior
#print axioms ge_pair_cross
#print axioms ge_preaxis
#print axioms ge_axis_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
