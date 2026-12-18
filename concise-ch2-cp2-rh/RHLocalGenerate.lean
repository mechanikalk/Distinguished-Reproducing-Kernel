import RHLocalSpan
import RHLocalCrossing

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

/-- If the two turns close on one pair of directions and a blank
    comparison at the unit is reciprocal, no nonblank point can be
    missed by both generators of a single closed state. -/
theorem local_no_hidden (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (zero : Origin Q o)
    (axis : ∀ j, R e j → Contact.A Q f j)
    (recip : ∀ k, ¬ Origin Q k → sx_quiet Q e k → sx_quiet Q k e)
    (generate : ∀ C : X → Prop, C e →
      (∀ x y, R x y → C x → C y) →
      (∀ H G, Contact.Paired Q H G → ∀ x y, H x y → C x → C y) →
      (∀ x y z, IntrinsicSum Q x y z → C x → C y → C z) → ∀ x, C x)
    (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x := by
  let C := fun v => ∀ k, ¬ Origin Q k → sx_quiet Q e k → sx_quiet Q f k → sx_quiet Q k v
  have move : ∀ u v, R u v → C u → C v := by
    intro u v uv cu k live ek fk
    obtain ⟨j,ej⟩ := rot.1.left e
    obtain ⟨l,lk⟩ := rot.1.right k
    have nj : ¬ Origin Q j := fun z => (rot.1.origin ej).mpr z e loop
    obtain ⟨_,_,p,fj⟩ := (short_move sym loop whole rot fe (axis j ej)).resolve_left nj
    have ko : Same Q f k o := fun t ft =>
      ⟨fun h => (fk t ft h).elim,fun h => (zero t h).elim⟩
    have jk := rsl_read sym p fj ko
    have el := rr_quiet rot.1.flip ej lk (fun t jt kt => zero t ((jk t jt).mp kt))
    have fl := rr_quiet rot.1.flip fe lk ek
    exact rr_quiet rot.1 lk uv (cu l (fun z => live ((rot.1.origin lk).mp z)) el fl)
  have scale : ∀ H G, Contact.Paired Q H G → ∀ u v, H u v → C u → C v :=
    fun _ _ p _ _ uv cu k nk ek fk => oc_quiet sym (repeat_paired.mp p) uv (cu k nk ek fk)
  have plus : ∀ u v w, IntrinsicSum Q u v w → C u → C v → C w := by
    rintro u v w ⟨_,probe,sum⟩ cu cv k nk ek fk
    have miss {a} (ca : C a) : Same Q k a o := fun t kt =>
      ⟨fun h => (ca k nk ek fk t kt h).elim,fun h => (zero t h).elim⟩
    have wo := probe.compatible nk (miss cu) (miss cv) sum (probe.zero zero o).1
    exact fun t kt wt => zero t ((wo t kt).mp wt)
  have all := generate C (fun k nk ek _ => recip k nk ek) move scale plus
  intro t xt
  exact all t x (fun z => z t xt) ex fx x (.inl rfl) (sym _ _ xt)

/-- A single reversible step suffices to move the unit test to
    the blank, where the preceding generation argument applies. -/
theorem local_from_generation (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (zero : Origin Q o) (slide : Slide Q f T) (oe : T o e)
    (axis : ∀ j, R e j → Contact.A Q f j)
    (recip : ∀ k, ¬ Origin Q k → sx_quiet Q e k → sx_quiet Q k e)
    (generate : ∀ C : X → Prop, C e →
      (∀ x y, R x y → C x → C y) →
      (∀ H G, Contact.Paired Q H G → ∀ x y, H x y → C x → C y) →
      (∀ x y z, IntrinsicSum Q x y z → C x → C y → C z) → ∀ x, C x) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  have ef : sx_quiet Q f e := fun t ft et =>
    rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et)
  have pin (x : X) (xe : Q x e) (fx : sx_quiet Q f x) : SameRow Q x e := by
    obtain ⟨a,ax⟩ := slide.toParallel.onto x
    have ao := (slide.toParallel.compare (fun z => z e loop) ax oe).mpr (rb_shift_meet sym xe loop)
    have za := local_no_hidden (x:=a) sym loop whole rot fe zero axis recip generate (fun t et at' => zero t ((ao t et).mp at'))
      (fun t ft at' => fx t ft ((slide.along ax t ft).mp at'))
    exact pmx_row sym (pmx_of slide.toParallel) ax oe
      (fun t => ⟨fun q => (za t q).elim,fun q => (zero t q).elim⟩)
  have fibre (x : X) (fx : Contact.Agree Q f x e) : Contact.A Q e x := by
    have quiet : sx_quiet Q f x := fun t ft xt =>
      ef t ft (((frame_directional sym).mp fx t ft).mp xt)
    rcases pin_split sym loop whole pin quiet with a|silence
    · exact frame_direction.mpr a
    exact .inr (fun ⟨t,_,xt⟩ => local_no_hidden sym loop whole rot fe zero axis recip generate
      silence quiet t xt)
  have fw : ContactForward Q f T :=
    ⟨slide.toParallel.total,fun nk h g => (slide.toParallel.compare nk h g).mp,slide.along⟩
  exact local_separate sym loop whole rot fe fibre zero fw oe

#print axioms local_no_hidden
#print axioms local_from_generation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
