import BYjRest
import BEBox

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Two units of precision suffice for the simultaneous comparison.
    The multiplier s is positive and is cancelled in the reverse test. -/
theorem byj_compare (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (mm : IntrinsicSum Q m m j)
    (hn : rc_count Q e o n) (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hx : Whole Q e o x) (hv : Whole Q e o v)
    (sx : am_mul Q e o s x y) (uv : IntrinsicSum Q u v y)
    (small : BEBox Q e o j s n u) :
    (BEBox Q e o j e n x → BEBox Q e o m s n v) ∧
    (BEBox Q e o j s n v → BEBox Q e o m e n x) := by
  have grp := an_group w
  obtain ⟨d,ee⟩ := grp.reversible.toProbeSum.total e e
  obtain ⟨l,ss⟩ := grp.reversible.toProbeSum.total s s
  have hd := rc_succ (count_one w) ee
  have nd := ri_two_live w ee
  have hj := count_add w hm hm mm
  have dm := (ri_double w ee).mpr mm
  have ds := (ri_double w ee).mpr ss
  have se := am_one_right w (cd_axis w hs)
  constructor
  · intro bound
    have sy := be_times w (be_self w hs) sx se bound
    exact be_reduce w hd nd hm hs hn hv dm ds
      (be_diff w hj hs hs sy small (an_swap w uv) ss)
  intro bound
  have hy := whole_mul w (.inl hs) hx sx
  have mid := be_reduce w hd nd hm hs hn hy dm ds (be_add w hj hs hs small bound uv ss)
  obtain ⟨a,_,sm⟩ := cd_mul w hs hm
  obtain ⟨b,c,r,my,nn,sc,box⟩ := mid
  have ax := am_compose w (aq_comm w sm (cd_axis w hm)) sx my
  exact be_reduce w hs ns hm (count_one w) hn hx sm se ⟨b,c,r,ax,nn,sc,box⟩

#print axioms byj_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
