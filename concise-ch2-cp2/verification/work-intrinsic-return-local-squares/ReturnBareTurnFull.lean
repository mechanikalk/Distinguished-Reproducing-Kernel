import ReturnBareTurn

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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


/-- The tested transverse map itself preserves every paired reading on
    every pair of inputs. Only one positive overlap per radial label
    enters the proof. The preserved contact need not use the unit row. -/
theorem wt_every (sym : ∀ x y, Q x y → Q y x)
    (m : pmx_map Q M) (oe : M o e) (r : sgl_axis Q e o)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e) (split : ws_step Q e f M)
    (test : ∀ a, Radial Q e a → a=o ∨
      ∃ H J, pmv_pair Q H J ∧ ent_survives Q D H ∧ Chain H H e a) :
    ∀ x y u v, D x u → D y v → ent_same Q x y u v := by
  have h := wt_overlap sym m oe r q d fe split test
  obtain ⟨step,_,proj⟩ := ws_local sym m oe q r split
  have nf : ¬ Origin Q f := fun z => pmx_live sym step ((d.origin fe).mp z)
  obtain ⟨zero,_,axis,_⟩ := ent_facts h
  obtain ⟨_,rot,_⟩ := rdr_geometry (cpx_read h)
  have st : co_stage Q e o := ⟨sym,zero,⟨M,h.2.1⟩,rot.1,axis⟩
  have seen (x : X) (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x := by
    obtain ⟨a,ax⟩ := m.2.1 x
    obtain ⟨b,bo⟩ := m.2.1 o
    have contact := (pmx_contact sym step q).2
    have ae := (contact _ _ ax).mpr ex
    have be := (contact _ _ bo).mpr (fun t _ => zero t)
    have row := proj _ _ _ _ ax bo ae be fx (fun t _ => zero t)
    exact fun t xt => zero t ((pmx_row sym m ax bo row t).mp xt)
  obtain ⟨_,pin⟩ := rg_pin st q nf seen
  have trial : co_trials Q e o D := by
    apply rg_trials st q d fe pin
    intro a ra
    rcases test a ra with eq|⟨H,J,p,hit,ea⟩
    · exact .inl eq
    have v := (cpx_pairs h).1 H J p
    exact .inr ⟨H,J,v,(ent_overlap d v).mp hit,ea⟩
  intro x y u v xu yv H J p
  have pair := (cpx_pairs h).1 H J p
  obtain ⟨i,xi⟩ := pair.1.1 x
  obtain ⟨j,ij⟩ := d.left i
  obtain ⟨k,uk⟩ := pair.1.1 u
  have row := mt_every st d trial pair xu xi ij uk
  exact (ent_row pair xi).trans ((d.edge ij yv).trans ((row v).trans (ent_row pair uk).symm))

theorem wt_restore (sym : ∀ x y, Q x y → Q y x)
    (m : pmx_map Q M) (oe : M o e) (r : wt_axis Q e o D)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e) (split : ws_step Q e f M) :
    ∀ x y u v, D x u → D y v → ent_same Q x y u v := by
  apply wt_every sym m oe (wt_forget r) q d fe split
  intro a ra
  rcases r a ra with eq|⟨H,J,x,y,p,h,xy,k,u,v,eu,xv,uv⟩
  · exact .inl eq
  exact .inr ⟨H,J,p,⟨e,x,u,v,eu,xv,h,uv⟩,(sgl_witness p h xy k).1⟩

#print axioms wt_every
#print axioms wt_restore
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
