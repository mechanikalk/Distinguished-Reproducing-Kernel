import ReturnBallNew
import ReturnBallPull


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- The doubled unit belongs to both fields. On the interior reciprocal
    table the two signs occur together. A different comparison v is
    itself outside the smaller field and occurs on both diagonals. -/
theorem bs_pair :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o d m : X) (E F O b n : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop)
      (G : X → Y → Prop) (x a u v : Y),
      hr_gap K L e f o S ∧ hr_gap C D E F O A ∧
      gp_copy (Links K) e C D E G ∧ G d b ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧
      Plus (Links K) e f m d o ∧ Plus (Links C) E F n b O ∧
      ¬ bs_open (Links K) L d ∧ ¬ bs_open (Links K) L m ∧
      bs_axis (Links C) E D b ∧ bs_axis (Links C) E D n ∧
      (∀ y, UnitInterior (Links C) y → ¬ D y y n) ∧
      NormBelow (Links C) E F O x ∧ Times (Links C) E F x x a ∧ Times (Links C) E F a x b ∧
      Plus (Links C) E F x E u ∧ Cube (Links C) E u v ∧
      (∃ y, C y y v) ∧ (∃ y, UnitInterior (Links C) y ∧ D y y v) ∧
      ¬ (∃ z, G z x) ∧ ¬ (∃ z, G z v) := by
  obtain ⟨X,Y,K,L,C,D,e,f,o,d,E,F,O,b,S,A,G,_,_,_,p,q,_,miss,hit,copy,_,two,two',db,_⟩ := mc_pair
  have h := p.1.2.1
  have s := p.1.2.2.1
  have obs := p.1.2.2.2.2.1
  have k := q.1.2.1
  have t := q.1.2.2.1
  have ob' := q.1.2.2.2.2.1
  obtain ⟨m,md,left,right,_⟩ := bs_two h s p.1.1 obs two
  obtain ⟨n,nb,pos,neg,nd⟩ := bs_two k t q.1.1 ob' two'
  obtain ⟨x,a,u,v,j,c,ox,xx,ax,xe,uv,three,vx,sum,nv,cv,dv⟩ :=
    bs_new_value k t q.1.1 ob' two' hit
  have no : ¬ cb_cube (Links K) e f :=
    fun test => miss ((cb_image_of p.1.1 (fun _ _ => Iff.rfl) s.1.spine).mpr test)
  have ops := copy.2.2.2.2.2.1
  have far := gp_omit s t no copy.1 copy.2.1 ops.1 ops.2.2.1 xx ax two'
  refine ⟨X,Y,K,L,C,D,e,f,o,d,m,E,F,O,b,n,S,A,G,x,a,u,v,p,q,copy,db,two,two',md,nb,
    fun cell => miss (left.mp ((bs_range h s obs d).1.mp cell)),
    fun cell => miss (right.mp ((bs_range h s obs m).1.mp cell)),
    pos.mpr hit,neg.mpr hit,nd,ox,xx,ax,xe,uv,cv,dv,far,?_⟩
  exact fun old => far (bs_pull s t copy.1 copy.2.1 ops.1 ops.2.2.1 two' three nv vx sum old)

#print axioms bs_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
