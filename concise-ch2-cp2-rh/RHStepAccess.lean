import RHStepRow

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


theorem step_start (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    Contact.Reproduce Q e ∧ ∃ o, Origin Q o := by
  obtain ⟨j,ej⟩ := blank_total share e
  have quiet := (spin_quiet sym).mp ej.1
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => blank_output sym share ej (fun t => quiet t (all t)) e loop
  have run := (lift_square sym loop off).mpr roots
  obtain ⟨o,eo,jo⟩ := step_project total j
  refine ⟨run,o,?_⟩
  rcases contact_reach sym loop run (frame_direction.mp eo) with z|⟨_,_,p,h⟩
  · exact z
  obtain ⟨v,ev⟩ := p.2.1.1 e
  have a := frame_direction.mpr (p.2.1.aligned ev)
  exact (quiet v a ((jo v a).mpr ((p.2.2 h ev).mp loop))).elim

/-- A live output at the blank, before any transport of comparisons. -/
theorem step_live (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) (ff : Q f f)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    ∃ w r, Q w e ∧ sx_quiet Q f w ∧ LocalStep Q e f o r ∧
      sx_quiet Q f r ∧ ¬ Origin Q r := by
  obtain ⟨r,h⟩ := step_total rows o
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
  exact blank_apart sym loop ff zero (step_both rows) share ((fd e).mpr de)

theorem step_scale (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u)
    (we : Q w e) (fw : sx_quiet Q f w) (fx : sx_quiet Q f x) (live : ¬ Origin Q x) :
    ∃ H G, sc_pair Q H G ∧ H x w := by
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (step_project (step_total rows)) x with ex|⟨t,et,xt⟩
  · exact (live (blank_both sym zero (step_both rows) ex fx)).elim
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z x (sym _ _ xt))
  obtain ⟨b,bx⟩ := p.2.1.2.1 x
  have be := sym _ _ ((p.2.2 h bx).mpr (sym _ _ xt))
  have q := rb_shift_back (sc_swap sym p)
  have fb := (spin_quiet sym).mp (oc_quiet sym q bx fx)
  have bw := step_both rows b w ((frame_directional sym).mpr (rb_shift_meet sym be we))
    (fun i fi => ⟨fun a => (fb i fi a).elim,fun a => ((spin_quiet sym).mp fw i fi a).elim⟩)
  obtain ⟨_,r',sat⟩ := ge_saturate q
  exact ⟨_,_,r',sat _ _ _ bx bw⟩

theorem step_across (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) (ff : Q f f)
    (we : Q w e) (fw : sx_quiet Q f w) (ej : TestAt Q f e e j) (fv : TestAt Q f e f v)
    (p : sc_pair Q H G) (ft : H f t) (et : Q e t) :
    ∃ b, sx_quiet Q e b ∧ Q b v := by
  have vw := (fv.2 f w ff we fw Eq Eq (repeat_paired.mpr (sc_refl Q)) v f rfl rfl).mpr ff
  obtain ⟨_,_,a,vw'⟩ := step_scale sym loop run zero rows we fw fv.1 (fun z => z w vw)
  obtain ⟨i,ji⟩ := p.1.1 j
  have iw := (ej.2 f w ff we fw _ _ (repeat_paired.mpr p) i t ji ft).mpr (sym _ _ et)
  obtain ⟨b,bi⟩ := a.2.1.2.1 i
  have eb := oc_quiet sym (rb_shift_back (sc_swap sym a)) bi (oc_quiet sym p ji ej.1)
  exact ⟨b,eb,sym _ _ ((a.2.2 vw' bi).mpr (sym _ _ iw))⟩

#print axioms step_start
#print axioms step_live
#print axioms step_scale
#print axioms step_across
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
