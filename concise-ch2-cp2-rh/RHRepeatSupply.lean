import RHRepeatScalar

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Reproduce a live comparison by a cell in the reference row.
    The inverse motion explicitly detects the reversed reading. -/
theorem repeat_supply (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (comm : hs_pair_order Q)
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H G u, sc_pair Q H G ∧ H e u ∧ H u a) :
    Contact.Reproduce Q e := by
  intro a ea
  rcases roots a (frame_direction.mp ea) with z|⟨H,G,u,p,eu,ua⟩
  · exact .inl z
  obtain ⟨v,ve⟩ := p.2.1.2.1 e
  have ru := (p.1.2.2 eu e).mp am_unit
  have rv := (p.2.1.2.2 ve e).mpr am_unit
  have first : Contact.Match Q e u e u := fun _ _ q _ _ h j =>
    sc_row (repeat_paired.mp q) h j u
  exact .inr ⟨e,u,u,v,frame_direction.mpr ru,frame_direction.mpr rv,
    first,repeat_opposite comm p eu ve,repeat_read sym comm p ve ua,
    _,_,e,repeat_paired.mpr (rb_shift_back p),eu,loop⟩

/-- In the presence of a perpendicular motion and a slide, crossing
    closure recovers the return law. Its converse uses neither. -/
theorem repeat_iff (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e) :
    Contact.Reproduce Q e ↔ hs_axis_closure Q e := by
  refine ⟨repeat_closure sym loop,?_⟩
  intro closed
  have ne : ¬ Origin Q e := fun z => z e loop
  have nf : ¬ Origin Q f := fun z => ne ((rot.1.origin fe).mp z)
  have quiet : sx_quiet Q e f := fun t et => hs_perp_line rot fe (rw_align et)
  have off := ge_off sym nf quiet
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a :=
    fun al => hs_closure_axes zero sym closed al
  have comm : hs_pair_order Q :=
    fun p q h i j k => hs_pencil_commute sym rot fe zero slide oe axes off p q h i j k
  exact repeat_supply sym loop comm (hs_closure_roots sym rot fe zero slide oe off ne closed)

/-- On the face where the unit contacts itself the only remaining
    condition here is the separately displayed geometric base. -/
theorem repeat_support (loop : Q e e) :
    (∃ K L, rax_solution Q e K L) ↔
    Contact.Reproduce Q e ∧ ∃ o f R N, hs_frame_base Q e o f R N := by
  apply Iff.trans hs_frame_support.symm
  constructor
  · rintro ⟨o,f,R,N,base,closed⟩
    have copy := base
    obtain ⟨sym,z,_,rot,fe,slide,oe,_⟩ := copy
    exact ⟨(repeat_iff sym loop rot fe z slide oe).mpr closed,o,f,R,N,base⟩
  rintro ⟨run,o,f,R,N,base⟩
  exact ⟨o,f,R,N,base,repeat_closure base.1 loop run⟩

#print axioms repeat_supply
#print axioms repeat_iff
#print axioms repeat_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
