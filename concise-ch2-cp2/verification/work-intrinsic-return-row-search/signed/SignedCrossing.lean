import SignedPencilPaths

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}

/-- One use of closure supplies axis transitivity, before the argument
    that all paired motions commute. -/
theorem hs_closure_axes (zero : Origin Q o) (sym : ∀ x y, Q x y → Q y x)
    (all : hs_axis_closure Q e) {a : X} (al : Aligned Q e a) :
    SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a := by
  let S := fun x => ∃ H G, sc_pair Q H G ∧ H e x
  have init : S e := ⟨_,_,sc_refl Q,rfl⟩
  have step : ∀ H G, sc_pair Q H G → ∀ x z y, S x → H x z → (G z y ∨ G y z) → S y := by
    rintro H G h x z y ⟨A,B,p,ex⟩ xz (zy|yz)
    · exact ⟨_,_,sc_join (sc_join p h) (sc_swap sym h),z,⟨x,ex,xz⟩,zy⟩
    exact ⟨_,_,sc_join (sc_join p h) (rb_shift_back (sc_swap sym h)),z,⟨x,ex,xz⟩,yz⟩
  rcases all S init step a al with blank|⟨H,G,h,ea⟩
  · exact .inl (fun t => ⟨fun q => (zero t q).elim,fun q => (blank t q).elim⟩)
  exact .inr ⟨H,G,pmv_of h,ea⟩

/-- Change a partner to a relation with the same output rows. -/
theorem hs_replace_partner (sym : ∀ x y, Q x y → Q y x)
    (p : sc_pair Q A B) (q : sc_pair Q H G)
    (same : ∀ {x u v}, B x u → H x v → SameRow Q u v) : sc_pair Q A H := by
  refine ⟨p.1,q.1,?_⟩
  intro x y u v xu yv
  obtain ⟨w,yw⟩ := p.2.1.1 y
  exact (p.2.2 xu yw).trans (rw_column sym (same yw yv))

/-- Enlarge a common motion on both legs without changing its readings. -/
theorem hs_expand_common (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q D D) :
    ∃ C, sc_pair Q C C ∧ ∀ x y z, D x y → SameRow Q y z → C x z := by
  obtain ⟨C,p,sat⟩ := ge_saturate m
  exact ⟨C,hs_replace_partner sym p p
    (fun xy xz => sc_row p (sat _ _ _ xy (fun _ => Iff.rfl)) xz),sat⟩

/-- The forward crossing acts identically on the two contact slots. -/
theorem hs_cross_common (sym : ∀ x y, Q x y → Q y x) (comm : hs_pair_order Q)
    (h : sc_pair Q H G) : sc_pair Q (Chain H G) (Chain H G) := by
  have p := sc_join h (sc_swap sym h)
  refine hs_replace_partner sym p p ?_
  rintro x u v ⟨a,xa,au⟩ ⟨b,xb,bv⟩
  exact comm (sc_swap sym h) h xa au xb bv

/-- The backward crossing acts by inverse motions on the two slots.
    Reversal also interchanges the order of the two arrows. -/
theorem hs_cross_inverse (sym : ∀ x y, Q x y → Q y x) (h : sc_pair Q H G) :
    sc_pair Q (Chain H (fun x y => G y x)) (fun x y => Chain H (fun i j => G j i) y x) := by
  have p := sc_join h (rb_shift_back (sc_swap sym h))
  refine ⟨p.1,(rb_shift_back p).1,?_⟩
  rintro x y u v xu ⟨z,vz,yz⟩
  exact p.2.2 xu ⟨z,yz,vz⟩

/-- The inverse-partner property is closed under composition when
    the paired motions commute on rows. -/
theorem hs_compose_inverse (sym : ∀ x y, Q x y → Q y x) (comm : hs_pair_order Q)
    (p : sc_pair Q A (fun x y => A y x)) (q : sc_pair Q B (fun x y => B y x)) :
    sc_pair Q (Chain A B) (fun x y => Chain A B y x) := by
  have m := sc_join p q
  refine hs_replace_partner sym m (rb_shift_back m) ?_
  rintro x u v ⟨a,ax,ua⟩ ⟨b,vb,bx⟩
  exact comm
    (rb_shift_back p) (rb_shift_back q) ax ua bx vb

#print axioms hs_closure_axes
#print axioms hs_replace_partner
#print axioms hs_expand_common
#print axioms hs_cross_common
#print axioms hs_cross_inverse
#print axioms hs_compose_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
