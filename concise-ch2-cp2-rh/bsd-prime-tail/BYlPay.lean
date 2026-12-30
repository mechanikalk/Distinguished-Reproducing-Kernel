import BYjBound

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

/-- Pay the two parts of the prime contribution separately.
    The number l of primes costs l/r on the square term
    and c*l/n on the bounded early readings. -/
theorem byl_pay (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hf : rc_count Q e o a) (hl : rc_count Q e o l)
    (hc : rc_count Q e o c) (hn : rc_count Q e o n)
    (hb : rc_count Q e o b) (hu : rc_count Q e o u)
    (fl : am_mul Q e o a l d) (dr : Within Q e o d r)
    (fc : am_mul Q e o a c i) (il : am_mul Q e o i l t) (tn : Within Q e o t n)
    (cn : am_mul Q e o c n s) (rs : am_mul Q e o r s z)
    (bz : IntrinsicSum Q b z h) (hl' : am_mul Q e o h l y)
    (ru : am_mul Q e o r u x) (box : Box Q e o x y)
    (fu : am_mul Q e o a u v)
    (nn : am_mul Q e o n n q) (bq : IntrinsicSum Q b q g) : Box Q e o v g := by
  have hd := count_mul w hf hl fl
  have hs := count_mul w hc hn cn
  have hz := count_mul w hr hs rs
  have hh := count_add w hb hz bz
  have hq := count_mul w hn hn nn
  obtain ⟨α,_,ax⟩ := cd_mul w hf (count_mul w hr hu ru)
  obtain ⟨β,_,ay⟩ := cd_mul w hf (count_mul w hh hl hl')
  obtain ⟨γ,_,db⟩ := cd_mul w hd hb
  obtain ⟨δ,_,rb⟩ := cd_mul w hr hb
  obtain ⟨η,_,dz⟩ := cd_mul w hd hz
  obtain ⟨θ,_,rq⟩ := cd_mul w hr hq
  obtain ⟨ι,_,rg⟩ := cd_mul w hr (count_add w hb hq bq)
  have hy := am_compose w fl (aq_comm w hl' (cd_axis w hl)) ay
  have dc := packet_commute w (aq_comm w fl (cd_axis w hl)) (aq_comm w fc (cd_axis w hc))
    (aq_comm w il (cd_axis w hl))
  obtain ⟨κ,_,ds⟩ := cd_mul w hd hs
  have nt := aq_comm w (am_compose w (aq_comm w dc (cd_axis w hd)) cn ds) (cd_axis w hn)
  have first := be_mono w hb dr (aq_comm w db (cd_axis w hb)) (aq_comm w rb (cd_axis w hb))
  have second := be_mono w hr (be_mono w hn tn nt nn) (packet_commute w ds rs dz) rq
  exact be_drop w hr nr (count_add w hb hq bq) (.inl (count_mul w hf hu fu))
    (packet_commute w fu ru ax) rg
    (be_extent w (bds_harmonic_add w first second (ag_distrib w bz db dz hy)
      (ag_distrib w bq rb rq rg)) (bq_box_mul w (be_self w hf) box ax ay))

#print axioms byl_pay
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
