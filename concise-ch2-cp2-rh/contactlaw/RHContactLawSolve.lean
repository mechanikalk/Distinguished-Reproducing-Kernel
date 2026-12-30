import RHContactLawSelection


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

variable {A₁ A₂ A₃ U₁ U₂ U₃ Z₁ Z₂ : X × X × X}

/-- Solve a nonsingular three-column system using the adjugate on
    the transposed columns. All three divisions have the same divisor. -/
theorem contactlaw_solve (w : rw_marked Q e o f M D P)
    (vol : hp_det Q e o A₁ A₂ A₃ d) (nd : ¬ SameRow Q d o)
    (hz : hp_axes Q e Z₁) :
    ∃ Z₂, hp_axes Q e Z₂ ∧ hp_mulVec Q e o A₁ A₂ A₃ Z₂ Z₁ := by
  have rd := hp_det_axis w vol
  obtain ⟨i,id'⟩ := ap_divide w rd hz.1 nd
  obtain ⟨j,jd⟩ := ap_divide w rd hz.2.1 nd
  obtain ⟨k,kd⟩ := ap_divide w rd hz.2.2 nd
  have hq : hp_axes Q e (i,j,k) := ⟨ad_axis w id',ad_axis w jd,ad_axis w kd⟩
  have dq : hp_smul Q e o d (i,j,k) Z₁ :=
    ⟨aq_comm w id' rd,aq_comm w jd rd,aq_comm w kd rd⟩
  obtain ⟨hf,hg,hh,N,fg,hn⟩ := hp_transpose_det w vol
  obtain ⟨I,gh⟩ := hp_total w hg (A₁.2.2,A₂.2.2,A₃.2.2)
  obtain ⟨J,hf'⟩ := hp_total w hh (A₁.1,A₂.1,A₃.1)
  obtain ⟨Z₂,act⟩ := hp_vec_total w hq I J N
  have ax := hp_vec_axes w (hp_wedge_axes w hh gh) (hp_wedge_axes w hf hf')
    (hp_wedge_axes w hg fg) act
  obtain ⟨s,t,u⟩ := hp_adjugate w hf hg hh hq gh hf' fg hn act dq
  exact ⟨Z₂,ax,hp_dot_swap w ax s,hp_dot_swap w ax t,hp_dot_swap w ax u⟩

/-- Extend the leading two columns by the last coordinate vector.
    The determinant of that completed system is the leading minor. -/
theorem contactlaw_extend (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A₁) (hb : hp_axes Q e A₂)
    (m : hp_minor Q e o A₁.1 A₁.2.1 A₂.1 A₂.2.1 d) :
    hp_det Q e o A₁ A₂ (o,o,e) d := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨i,h₁⟩ := hp_minor_total w ha.2.1 ha.2.2 A₂.2.1 A₂.2.2
  obtain ⟨j,h₂⟩ := hp_minor_total w ha.2.2 ha.1 A₂.2.2 A₂.1
  exact ⟨ha,hb,⟨am_null w,am_null w,am_unit⟩,(i,j,d),⟨h₁,h₂,m⟩,
    o,o,d,d,am_zero_left,am_zero_left,am_one_left,(zero d).1,(zero d).1⟩

#print axioms contactlaw_solve
#print axioms contactlaw_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
