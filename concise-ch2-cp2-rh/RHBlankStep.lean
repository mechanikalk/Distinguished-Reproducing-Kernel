import RHBlankAccess

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- A blank reading at a contact d of the mark f detects every
    possible b on f. Only double negation of access is required. -/
theorem blank_axis_zero (sym : ∀ x y, Q x y → Q y x)
    (reach : ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ H G, sc_pair Q H G ∧ H f t)
    (df : Q d f) (fb : Contact.A Q f b) (miss : sx_quiet Q d b) : Origin Q b := by
  intro t bt
  apply reach b fb (fun z => z t bt)
  rintro ⟨_,_,p,h⟩
  obtain ⟨v,dv⟩ := p.2.1.1 d
  exact (spin_quiet sym).mp miss v (frame_direction.mpr (p.2.1.aligned dv))
    ((p.2.2 h dv).mp (sym _ _ df))

/-- On the blank input the middle point of the unit diagram is
    silent on f and contacts e. The output cannot be blank, since
    then f and the corner would admit this same middle point. -/
theorem blank_step (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (ff : Q f f)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    ∃ w r, Q w e ∧ sx_quiet Q f w ∧ LocalStep Q e f o r ∧
      sx_quiet Q f r ∧ ¬ Origin Q r := by
  obtain ⟨r,h⟩ := (lift_equality.mp eq).1 o
  have step := h
  obtain ⟨d,de,df,or',a,b,w,u,ea,oa,fb,ab,we,bw,eu,uw,ru⟩ := h
  have projected {a b : X} (z : Origin Q b) (ea : Contact.A Q e a)
      (oa : Contact.Agree Q e b a) : Origin Q a := by
    rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,x⟩
    · exact z
    obtain ⟨t,et⟩ := p.2.1.1 e
    exact (z t ((oa t (frame_direction.mpr (p.2.1.aligned et))).mpr
      ((p.2.2 x et).mp loop))).elim
  have za := projected zero ea oa
  have reach := blank_access sym zero (fun t h => blank_output sym share h zero)
  have zb := blank_axis_zero sym reach df fb ((spin_quiet sym).mpr
    (fun t dt bt => za t ((ab t dt).mpr bt)))
  have fw : sx_quiet Q f w := (spin_quiet sym).mpr
    (fun t ft wt => zb t ((bw t ft).mpr wt))
  refine ⟨w,r,we,fw,step,(spin_quiet sym).mpr (fun t ft rt => zero t ((or' t ft).mpr rt)),?_⟩
  intro z
  have zu := projected z eu ru
  have dw : sx_quiet Q d w := (spin_quiet sym).mpr fun t dt wt => zu t ((uw t dt).mpr wt)
  have fd := blank_unique (blank_total share) ff df we fw dw
  exact blank_apart sym loop ff zero (lift_two_axes eq) share ((fd e).mpr de)

/-- Scale any live point silent at f to the unique such row
    contacting e. This is independent of perpendicularity of e,f. -/
theorem blank_scale (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (we : Q w e) (fw : sx_quiet Q f w) (fx : sx_quiet Q f x) (live : ¬ Origin Q x) :
    ∃ H G, sc_pair Q H G ∧ H x w := by
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (lift_at_mark eq) x with ex|⟨t,et,xt⟩
  · exact (live (blank_both sym zero (lift_two_axes eq) ex fx)).elim
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z x (sym _ _ xt))
  obtain ⟨b,bx⟩ := p.2.1.2.1 x
  have be := sym _ _ ((p.2.2 h bx).mpr (sym _ _ xt))
  have q := rb_shift_back (sc_swap sym p)
  have fb := (spin_quiet sym).mp (oc_quiet sym q bx fx)
  have bw := lift_two_axes eq b w ((frame_directional sym).mpr (rb_shift_meet sym be we))
    (fun i fi => ⟨fun a => (fb i fi a).elim,fun a => ((spin_quiet sym).mp fw i fi a).elim⟩)
  obtain ⟨_,r',sat⟩ := ge_saturate q
  exact ⟨_,_,r',sat _ _ _ bx bw⟩

/-- Carry the blank to the middle point. Reflection of (5) survives
    the paired change that transports the original local step. -/
theorem blank_travel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (we : Q w e) (fw : sx_quiet Q f w) (step : LocalStep Q e f o r)
    (fr : sx_quiet Q f r) (live : ¬ Origin Q r) :
    ∃ N, ContactForward Q f N ∧ N o w ∧
      ∀ k x y u v, N x u → N y v → Contact.Agree Q k u v → Contact.Agree Q k x y := by
  obtain ⟨_,_,p,rw⟩ := blank_scale sym loop run zero eq we fw fr live
  obtain ⟨_,q,h,oo⟩ := lift_keep_blank zero p rw
  refine ⟨_,(contact_conjugate sym (lift_step sym eq) q).1,⟨o,r,oo,step,h⟩,?_⟩
  rintro k x y u v ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩ same
  have bd := hs_pair_same sym q bu dv ((frame_directional sym).mp same)
  have ac := ((lift_equality.mp eq).2 k a c b d ab cd).mpr ((frame_directional sym).mpr bd)
  exact (frame_directional sym).mpr (hs_pair_same sym (rb_shift_back q) ax cy
    ((frame_directional sym).mp ac))

#print axioms blank_axis_zero
#print axioms blank_step
#print axioms blank_scale
#print axioms blank_travel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
