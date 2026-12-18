import RHShearOpposite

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
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- At the transverse blank, a contact with e already determines
    the whole row. The test with interchanged probes is live because
    its value at e is the opposite just obtained. -/
theorem shear_pin (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (ef : Same Q f e o) (fo : Same Q e f o) (ff : Q f f)
    (law : ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t) (xe : Q x e) (fx : Same Q f x o) :
    Contact.Row Q x e := by
  obtain ⟨n,⟨U,g,en⟩,k,nk⟩ := shear_opposite sym loop whole zero ef fo ff law
  obtain ⟨b,xn⟩ := g.total x n
  have be := g.compatible (fun h => h e loop) (rb_shift_meet sym xe loop)
    (fun _ _ => Iff.rfl) xn en
  have bf := g.compatible (fun h => h f ff)
    (fun t ft => (fx t ft).trans (ef t ft).symm) (fun _ _ => Iff.rfl) xn en
  have blank := shear_kernel sym loop whole zero ef fo ff law be bf
  have bo : Contact.Row Q b o := fun t =>
    ⟨fun a => (blank t a).elim,fun a => (zero t a).elim⟩
  have neg := (ir_carry_sum (dc_rows sym) am_refl am_refl bo).mp (shear_embed g xn)
  have off := shear_off sym zero fo ff
  obtain ⟨r,fr⟩ := g.total f e
  obtain ⟨col,re,rf⟩ := shear_column sym loop whole zero ef fo ff g fr
  have left {p : X} (s : IntrinsicSum Q p n o) : ContactMinor Q e f f e p n :=
    ⟨o,o,p,p,shear_miss sym zero fo p,shear_blank zero e f,
      shear_hit sym loop whole zero off ff p,shear_hit sym loop whole zero off loop p,s⟩
  have right : ContactMinor Q e r f e e n :=
    ⟨e,o,e,e,shear_hit sym loop whole zero off re e,shear_miss sym zero ef e,
      shear_hit sym loop whole zero off rf e,shear_hit sym loop whole zero off loop e,
      shear_embed g en⟩
  exact shear_only sym loop whole zero ef fo ff law
    ⟨e,f,f,e,e,r,e,n,shear_still sym zero ef g ef,col,left (shear_embed g en),
      ⟨k,nk⟩,n,left neg,right⟩

theorem shear_fibre (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (ef : Same Q f e o) (fo : Same Q e f o) (ff : Q f f)
    (law : ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t) (x : X) (fx : Contact.Agree Q f x e) :
    Contact.A Q e x := by
  have quiet {k a : X} (h : sx_quiet Q k a) : Same Q k a o :=
    fun t kt => ⟨fun p => (h t kt p).elim,fun p => (zero t p).elim⟩
  have miss : Same Q f x o :=
    fun t ft => ((frame_directional sym).mp fx t ft).trans (ef t ft)
  rcases pin_split sym loop whole
    (fun _ p s => shear_pin sym loop whole zero ef fo ff law p (quiet s))
    (fun t ft h => zero t ((miss t ft).mp h)) with along|ex
  · exact frame_direction.mpr along
  have blank := shear_kernel sym loop whole zero ef fo ff law (quiet ex) miss
  exact .inr (fun ⟨t,_,xt⟩ => blank t xt)

/-- A translation and two-direction separation follow together.
    No field, reversible probe, four-cycle or frame is supplied. -/
theorem shear_rank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (law : ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t) :
    (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
    ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (raw_projection sym loop whole)
  have ff := (rot.1.edge fe fe).mpr loop
  have nf : ¬ Origin Q f := fun h => h f ff
  have fo : Same Q e f o := fun t et =>
    ⟨fun h => (hs_perp_line rot fe (rw_align et) h).elim,fun h => (zero t h).elim⟩
  have ef : Same Q f e o := fun t ft =>
    ⟨fun h => (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ h)).elim,
     fun h => (zero t h).elim⟩
  obtain ⟨_,U,probe⟩ := shear_available sym loop whole zero ef fo ff law
  have step : ContactForward Q f (U e) :=
    ⟨probe.total e,fun nk h g sm => probe.compatible nk (fun _ _ => Iff.rfl) sm h g,
      fun {_ _} h => probe.compatible nf (fun t ft => (ef t ft).symm)
        (fun _ _ => Iff.rfl) (probe.zero zero _).1 h⟩
  have fibre := shear_fibre sym loop whole zero ef fo ff law
  obtain ⟨y,fy⟩ := probe.total e f
  exact ⟨local_separate sym loop whole rot fe fibre zero step (probe.zero zero e).2,
    U e,y,step,fy,((contact_corner sym loop zero rot fe probe fy).1 e (.inl rfl)).mpr loop⟩

#print axioms shear_pin
#print axioms shear_fibre
#print axioms shear_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
