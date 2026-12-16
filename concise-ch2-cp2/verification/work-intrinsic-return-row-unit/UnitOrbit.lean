import PolarReturn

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}


/-- Any unit vector can take the place of the mark under a symmetry
    of all contacts. First turn it onto the axis. Then the paired motion
    carrying e to that row agrees with its partner at e, hence everywhere. -/
theorem un_orbit (w : rw_marked Q e o f M D P) (h : ap_value Q e o x x e) :
    ∃ V, Bridge Q Q V ∧ V e x := by
  obtain ⟨a,V,v,xa,ra⟩ := rs_turns w (ra_origin w) x
  have na : ¬ SameRow Q a o := by
    intro ao
    have ox := (v.origin xa).mpr ((am_is_zero w).mpr ao)
    exact am_one_live w (ap_unique w h (ap_null w ox x))
  obtain ⟨A,B,p,ea⟩ := (ra_axis w ra).resolve_left na
  obtain ⟨b,eb⟩ := p.2.1.1 e
  have touch {t} (ta : Q t a) (tb : Q t b) : SameRow Q a b :=
    rw_touch w.2.2.2.2.2.2.2 ra (p.2.1.aligned eb) (w.1 _ _ ta) (w.1 _ _ tb)
  have ab : SameRow Q a b := by
    obtain ⟨n,en,_⟩ := (an_group w).inverse e
    rcases an_contact w en with ee|ne
    · have xx := (h.2 am_one_left).mpr ee
      exact touch ((v.edge xa xa).mp xx) ((p.2.2 ea eb).mp ee)
    obtain ⟨y,xy,_⟩ := (an_group w).inverse x
    obtain ⟨u,yu⟩ := v.left y
    obtain ⟨t,nt⟩ := p.1.1 n
    have yx := w.1 _ _ ((h.2 ((an_left w en).mpr xy)).mpr (w.1 _ _ ne))
    have tu := an_unique w ((an_right w en ra).mp (am_of p ea nt)) (an_bridge w v xy xa yu)
    exact touch ((tu a).mpr ((v.edge yu xa).mp yx)) ((p.2.2 nt eb).mp ne)
  have agree := (rw_faithful w p (sc_swap w.1 p) ea eb ab).1
  refine ⟨fun i j => ∃ k, A i k ∧ V j k,⟨?_,?_,?_⟩,a,ea,xa⟩
  · intro i
    obtain ⟨k,ik⟩ := p.1.1 i
    obtain ⟨j,jk⟩ := v.right k
    exact ⟨j,k,ik,jk⟩
  · intro j
    obtain ⟨k,jk⟩ := v.left j
    obtain ⟨i,ik⟩ := p.1.2.1 k
    exact ⟨i,k,ik,jk⟩
  rintro i j r s ⟨k,ik,rk⟩ ⟨l,jl,sl⟩
  obtain ⟨m,jm⟩ := p.2.1.1 j
  exact (p.2.2 ik jm).trans ((rw_column w.1 (agree j j l m jl jm am_refl)).symm.trans
    (v.edge rk sl).symm)

#print axioms un_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
