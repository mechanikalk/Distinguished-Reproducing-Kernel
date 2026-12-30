import BRScale
import BRLoop

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}
variable {S₀ : X → X → Prop}

/-- Test all representatives. A line-closed family need not come
    equipped with a rule for replacing names of the same row. -/
def BRPull (Q : X → X → Prop) (e o h b : X) (S₀ : X → X → Prop) (x U : X) : Prop :=
  ∀ a A, am_mul Q e o h x a → am_mul Q e o b U A → S₀ a A

theorem br_pull (w : rw_marked Q e o f M D P) (ch : BRScale Q e o n c d k r h b)
    (closed : BHClosed Q e o d k S₀) :
    BHClosed Q e o n c (BRPull Q e o h b S₀) := by
  intro x U y V z Z pt other out line first second g G hz bz
  obtain ⟨hh,_,hb,_⟩ := br_units w ch
  obtain ⟨a,hx,_⟩ := am_total w (zr_axis w hh) x
  obtain ⟨A,bu,_⟩ := am_total w (zr_axis w hb) U
  obtain ⟨f',hy,_⟩ := am_total w (zr_axis w hh) y
  obtain ⟨B,bv,_⟩ := am_total w (zr_axis w hb) V
  have hit := ((br_incidence w ch hx bu).2 y V z f' B g hy bv hz).mp line
  exact closed a A f' B g G (br_send w ch hx bu pt) (br_send w ch hy bv other)
    (br_send w ch hz bz out) hit (first a A hx bu) (second f' B hy bv)

theorem br_turn (w : rw_marked Q e o f M D P) (ch : BRScale Q e o n c d k r h b)
    (loop : BRLoop Q e o n c) : BRLoop Q e o d k := by
  intro a A target live
  obtain ⟨hh,nh,hb,nb⟩ := br_units w ch
  obtain ⟨x,hx⟩ := by_div w (zr_axis w hh) nh a
  obtain ⟨U,bu⟩ := by_div w (zr_axis w hb) nb A
  obtain ⟨test,third⟩ := br_incidence w ch hx bu
  obtain ⟨z,Z,pt,tan,back⟩ :=
    loop x U (test.mpr target) (fun uo => live ((am_zero w bu).mpr (.inr uo)))
  obtain ⟨g,hz,_⟩ := am_total w (zr_axis w hh) z
  obtain ⟨G,bz,_⟩ := am_total w (zr_axis w hb) Z
  refine ⟨g,G,br_send w ch hz bz pt,(third x U z a A g hx bu hz).mp tan,?_⟩
  rcases back with eq|line
  · exact .inl ((am_cancel w nh hx hz).mp eq)
  exact .inr ((third z Z x g G a hz bz hx).mp line)

theorem br_start (w : rw_marked Q e o f M D P) (ch : BRScale Q e o n c d k r h b)
    (loops : BRLoop Q e o d k) (pt : BJPoint Q e o c x U)
    (hx : am_mul Q e o h x a) (bu : am_mul Q e o b U A) (live : ¬ SameRow Q A o)
    (closed : BHClosed Q e o d k S₀) (seed : S₀ a A) : BRPull Q e o h b S₀ x U := by
  intro y V hy bv
  exact br_vertical w loops (br_send w ch hx bu pt) live (br_send w ch hy bv pt)
    (am_congr w hx hy am_refl am_refl) closed seed

#print axioms BRPull
#print axioms br_pull
#print axioms br_turn
#print axioms br_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
