import RHDiagReading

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

/-- Paired commutation moves a comparison to the inverse partner.
    This is where cyclicity under products enters the construction. -/
theorem diag_scale (sym : ∀ x y, Q x y → Q y x) (comm : hs_pair_order Q)
    (pair : sc_pair Q H G) (xy : H x y) (vu : G v u)
    (m : Contact.Match Q u s t x) : Contact.Match Q v s t y := by
  intro A B test i j vi tj
  have back := rb_shift_back (sc_swap sym pair)
  obtain ⟨a,at'⟩ := back.1.1 t
  obtain ⟨b,ab⟩ := test.1.1 a
  obtain ⟨l,jl⟩ := back.1.1 j
  have bl := comm back (repeat_paired.mp test) at' ab tj jl
  have read := m _ _ (repeat_paired.mpr (sc_join back (repeat_paired.mp test)))
    i b ⟨v,vu,vi⟩ ⟨a,at',ab⟩
  exact read.trans ((bl x).trans ((sc_swap sym pair).2.2 jl xy))

theorem diag_extend (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (comm : hs_pair_order Q)
    (pair : sc_pair Q H G) (xy : H x y) (vu : G v u)
    (xu : PathTurn Q f e x u) : PathTurn Q f e y v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have axis := normalize_axis sym norm ee
  refine ⟨(spin_quiet sym).mp (spin_silent sym pair xy vu ((spin_quiet sym).mpr xu.1)),?_⟩
  intro p q pf qe pq
  exact (incidence_match sym ee axis).mp (diag_scale sym comm pair xy vu
    ((incidence_match sym ee axis).mpr (xu.2 p q pf qe pq)))

/-- A comparison at the reference pins the image of any axial
    input a, including the blank. It gives every comparison at b. -/
theorem diag_axial (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (ff : Q f f)
    (comm : hs_pair_order Q)
    (fj : Contact.A Q f j) (jj : Q j j) (ea : Contact.A Q e a) (fb : Contact.A Q f b)
    (m : Contact.Match Q b j e a) (n : Contact.Match Q j s t e) :
    Contact.Match Q b s t a := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  rcases echo_cases sym norm ee a with z|⟨i,ai⟩
  · have zb : Origin Q b := by
      intro l bl
      obtain ⟨_,_,g,h⟩ := echo_move sym norm bl
        ((echo_line sym norm ff fb bl j).mp fj) jj
      obtain ⟨u,eu⟩ := g.1.1 e
      exact z u (sym _ _ ((m _ _ (repeat_paired.mpr g) j u h eu).mp jj))
    intro A B test i k bi _
    have zi := (sc_origin (repeat_paired.mp test) bi).mp zb
    exact ⟨fun h => (zi s h).elim,fun h => (z k (sym _ _ h)).elim⟩
  obtain ⟨_,_,g,h⟩ := echo_move sym norm ee ea ai
  obtain ⟨w,bw⟩ := g.2.1.1 b
  obtain ⟨y,ey⟩ := g.2.1.1 e
  have wj := (m _ _ (repeat_paired.mpr (sc_swap sym g)) w y bw ey).mpr
    (sym _ _ ((g.2.2 h ey).mp ee))
  have fw := frame_direction.mpr ((g.2.1.2.2 bw f).mp (frame_direction.mp fb))
  have jw := ge_touch (frame_direction.mp ((echo_line sym norm ff fj jj w).mp fw)) jj wj
  exact diag_scale sym comm g h bw (spin_change jw n)

#print axioms diag_scale
#print axioms diag_extend
#print axioms diag_axial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
