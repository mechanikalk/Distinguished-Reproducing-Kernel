import RHExactColumn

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


/-- The output is on the reading direction. Membership was not
    requested of the representative. -/
theorem exact_axis (sym : ∀ x y, Q x y → Q y x)
    (kt : Q k t) (h : ReturnedCell Q k x v) : Contact.A Q k v := by
  rcases h.2.2 with blank|run
  · exact .inr (fun ⟨i,_,vi⟩ => blank i vi)
  obtain ⟨a,av,ka,change⟩ := run k t (.inl am_refl) kt
  have step := normalize_second sym (exact_shared change) ka av kt
  exact (step.1 k).mp ((ka.1 k).mp (.inl am_refl))

/-- At any one returned contact a given paired change agrees
    everywhere with the square of an exact change. Move the second
    comparison through each factor. -/
theorem exact_square (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (kt : Q k t) (h : ReturnedCell Q k t v)
    (pair : sc_pair Q H G) (other : sc_pair Q A B)
    (xi : H x i) (ij : A i j) (xl : A x l) (lm : H l m) :
    Contact.Row Q j m := by
  have vk := h.2.1.mp kt
  obtain ⟨y,yv⟩ := pair.1.2.1 v
  obtain ⟨s,sk⟩ := pair.2.1.2.1 k
  have ky := frame_direction.mpr ((pair.1.2.2 yv k).mpr (frame_direction.mp (exact_axis sym kt h)))
  obtain ⟨a,b,ab,g,ya,av⟩ := exact_twice sym h vk ky ((pair.2.2 yv sk).mpr vk)
  have q := repeat_paired.mp (echo_pair sym p ab (exact_shared g))
  have sq {z r c d : X} (zr : H z r) (zc : ContactPath Q a v z c) (cd : ContactPath Q a v c d) :=
    diag_pin sym p pair (sc_join q q) yv ⟨a,ya,av⟩ vk vk zr ⟨c,zc,cd⟩
  obtain ⟨c,xc⟩ := g.1 x
  obtain ⟨d,cd⟩ := g.1 c
  obtain ⟨u,du⟩ := other.1.1 d
  obtain ⟨w,cw⟩ := other.1.1 c
  obtain ⟨n,ln⟩ := g.1 l
  obtain ⟨z,nz⟩ := g.1 n
  obtain ⟨r,wr⟩ := g.1 w
  have ju := rw_pair_congr other ij du (sq xi xc cd)
  have ur := exact_commute sym p ab g other cd du cw wr
  have wn := exact_commute sym p ab g other xc cw xl ln
  exact am_trans ju (am_trans ur (am_trans (rw_pair_congr q wr nz wn) (am_rev (sq lm ln nz))))

/-- No contact is specified in advance. A positive test on either
    side supplies the contact used to prove its own return. -/
theorem exact_order (r : ∀ k x, Q k x → ∃ v, ReturnedCell Q k x v) : hs_pair_order Q := by
  obtain ⟨sym,p⟩ := echo_contact.mpr (exact_echo r)
  intro H G A B x i j l m pair other xi ij xl lm
  have go (k t : X) (kt : Q k t) : Contact.Row Q j m := by
    obtain ⟨v,h⟩ := r k t kt
    exact exact_square sym p kt h pair other xi ij xl lm
  exact fun t => ⟨fun jt => (go j t jt t).mp jt,fun mt => (go m t mt t).mpr mt⟩

#print axioms exact_axis
#print axioms exact_square
#print axioms exact_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
