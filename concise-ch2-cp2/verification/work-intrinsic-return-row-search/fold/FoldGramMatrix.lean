import FoldGramAlgebra

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open NativeIncidencePlane (Times)
open PencilMoves (zero_axis product_axis)
open Fibres ContactsTest Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

variable {sign : Bool} {A₀ A₁ A₂ : X × X}
variable {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ x' y' z' : X}

/-- Expand the determinant of the three columns of a Hermitian table.
    The equation is written with all three negative terms moved to
    the left. No entry, including a diagonal, is divided out here. -/
theorem hs_tri_expand (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c)
    (rx : Aligned Q e x) (ry : Aligned Q e y) (rz : Aligned Q e z)
    (rx' : Aligned Q e x') (ry' : Aligned Q e y') (rz' : Aligned Q e z')
    (ab : am_mul Q e o a b i) (abc : am_mul Q e o i c d)
    (xy : am_mul Q e o x y j) (xyz : am_mul Q e o j z p)
    (rev : am_mul Q e o x' y' k) (back : am_mul Q e o k z' q)
    (xx : am_mul Q e o x x' l) (yy : am_mul Q e o y y' m) (zz : am_mul Q e o z z' n)
    (lc : am_mul Q e o l c u) (ma : am_mul Q e o m a v) (nb : am_mul Q e o n b r) :
    ∃ h g t s b₀, hp_det Q e o (a,x',z) (x,b,y') (z',y,c) h ∧
      IntrinsicSum Q v u g ∧ IntrinsicSum Q r g t ∧
      IntrinsicSum Q q p s ∧ IntrinsicSum Q s d b₀ ∧ IntrinsicSum Q t h b₀ := by
  obtain ⟨zb₀,zb,_⟩ := am_total w rz b
  obtain ⟨ay₀,ay,_⟩ := am_total w ra y'
  obtain ⟨zx₀,zx,_⟩ := am_total w rz x
  obtain ⟨yz₀,yz,_⟩ := am_total w ry z
  have front := hs_tri_turn w rx yz zx (hs_tri_turn w rz xy yz xyz)
  have right := hs_tri_turn w rb (aq_comm w zz rz') zb nb
  have mid := hs_tri_turn w ra yy (aq_comm w ay ry') ma
  obtain ⟨h₁,d₁,minor₁,col₁,s₁⟩ := hs_tri_term w rev zb
    (aq_comm w back rz') (aq_comm w right rz')
  obtain ⟨h₂,d₂,minor₂,col₂,s₂⟩ := hs_tri_term w zx ay
    (aq_comm w front ry) (aq_comm w mid ry)
  obtain ⟨h₃,d₃,minor₃,col₃,s₃⟩ := hs_tri_term w ab (aq_comm w xx rx')
    (aq_comm w abc rc) (aq_comm w lc rc)
  have add := (an_group w).reversible.toProbeSum
  obtain ⟨d₂₃,d₂d₃⟩ := add.total d₂ d₃
  obtain ⟨h,dh⟩ := add.total d₁ d₂₃
  obtain ⟨g,vu⟩ := add.total v u
  obtain ⟨t,rg⟩ := add.total r g
  obtain ⟨s,qp⟩ := add.total q p
  obtain ⟨b₀,sd⟩ := add.total s d
  obtain ⟨b₁,pd⟩ := add.total p d
  have tail := raq_medial w s₂ s₃ vu d₂d₃ pd
  have full := raq_medial w s₁ tail rg dh (az_rotate w qp pd sd)
  exact ⟨h,g,t,s,b₀,⟨⟨ra,rx',rz⟩,⟨rx,rb,ry'⟩,⟨rz',ry,rc⟩,(h₁,h₂,h₃),
    ⟨minor₁,minor₂,minor₃⟩,d₁,d₂,d₃,d₂₃,col₁,col₂,col₃,d₂d₃,dh⟩,vu,rg,qp,sd,full⟩

/-- Divide the six-term identity only by the common diagonal product.
    The scaled pair readings can vanish. -/
theorem hs_tri_normalize (w : rw_marked Q e o f M D P)
    (nd : ¬ SameRow Q d o)
    (da : am_mul Q e o d a u) (db : am_mul Q e o d b v) (dc : am_mul Q e o d c r)
    (dx : am_mul Q e o d x q) (dy : am_mul Q e o d y p) (dz : am_mul Q e o d z i)
    (vu : IntrinsicSum Q v u j) (rj : IntrinsicSum Q r j k)
    (qp : IntrinsicSum Q q p l) (ld : IntrinsicSum Q l d m) (ki : IntrinsicSum Q k i m) :
    ∃ g t s h, IntrinsicSum Q b a g ∧ IntrinsicSum Q c g t ∧
      IntrinsicSum Q y x s ∧ IntrinsicSum Q e s h ∧ IntrinsicSum Q t z h := by
  have add := (an_group w).reversible.toProbeSum
  have rd := ad_axis w da
  have pair {a b x y z : X} (ax : am_mul Q e o d a x) (by' : am_mul Q e o d b y)
      (xy : IntrinsicSum Q x y z) : ∃ t, IntrinsicSum Q a b t ∧ am_mul Q e o d t z := by
    obtain ⟨t,ab⟩ := add.total a b
    obtain ⟨v,dv,_⟩ := am_total w rd t
    exact ⟨t,ab,am_move w dv am_refl am_refl ((an_group w).single (ag_distrib w ab ax by' dv) xy)⟩
  obtain ⟨g,ba,dg⟩ := pair db da vu
  obtain ⟨t,cg,dt⟩ := pair dc dg rj
  obtain ⟨s,yx,ds⟩ := pair dy dx (an_swap w qp)
  obtain ⟨h,es,dh⟩ := pair (am_one_right w rd) ds (an_swap w ld)
  exact ⟨g,t,s,h,ba,cg,yx,es,hs_tri_cancel w nd dt dz dh ki⟩

#print axioms hs_tri_expand
#print axioms hs_tri_normalize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
