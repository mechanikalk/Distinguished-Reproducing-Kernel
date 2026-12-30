import RHAffineSum

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}


/-- The column partner returns every test in the same direction. -/
theorem affine_motion_read (m : Contact.Paired Q H G)
    (xu : H x u) (yv : H y v) (k : X) (h : Contact.Agree Q k x y) :
    Contact.Agree Q k u v := by
  intro t kt
  obtain ⟨b,bt⟩ := m.2.1.2.1 t
  exact (m.2.2 xu bt).symm.trans ((h b ((m.2.1.2.2 bt k).mpr kt)).trans (m.2.2 yv bt))


theorem affine_motion_row (m : Contact.Paired Q H G)
    (ax : H a x) (ay : H a y) : Contact.Row Q x y := by
  intro t
  obtain ⟨s,st⟩ := m.2.1.2.1 t
  exact (m.2.2 ax st).symm.trans (m.2.2 ay st)

theorem affine_motion_zero (m : Contact.Paired Q H G)
    (zero : Origin Q o) (ow : H o w) : Origin Q w := by
  intro t wt
  obtain ⟨s,st⟩ := m.2.1.2.1 t
  exact zero s ((m.2.2 ow st).mpr wt)

/-- Every generating projection remains a projection with the
    same test directions. Output membership has to hold for all
    names at the first pair. -/
theorem affine_motion_images (m : Contact.Paired Q H G)
    (cu : H c u) (dv : H d v) (link : ActiveLink Q a b c d)
    (first : ∀ g h, H a g → H b h → ActiveLink Q x y g h) :
    ActiveLink Q x y u v := by
  let F := fun i j => ∀ g h, H i g → H j h → ActiveLink Q x y g h
  have same : F a b ↔ F c d := by
    apply link
    intro e ee f i fi off k r s p q act rs ep eq rp sq
    have edge {w z g h : X} (rw : H r w) (sz : H s z) (pg : H p g) (qh : H q h) :
        ActiveLink Q w z g h :=
      fun _ good => good e ee f i fi off k w z g h act (affine_motion_read m rw sz f rs)
        ((m.1.2.2 pg e).mp ep) ((m.1.2.2 qh e).mp eq)
        (affine_motion_read m rw pg k rp) (affine_motion_read m sz qh k sq)
    constructor
    · intro old g h pg qh
      obtain ⟨w,rw⟩ := m.1.1 r
      obtain ⟨z,sz⟩ := m.1.1 s
      exact active_join (old w z rw sz) (edge rw sz pg qh)
    intro old w z rw sz
    obtain ⟨g,pg⟩ := m.1.1 p
    obtain ⟨h,qh⟩ := m.1.1 q
    exact active_join (old g h pg qh) (active_rev (edge rw sz pg qh))
  exact same.mp first u v cu dv

/-- With a contact in the second slot, an arbitrary pair of
    output names works. The projected difference permits renaming. -/
theorem affine_motion_link (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (m : Contact.Paired Q H G) (bt : Q b t)
    (ax : H a x) (by' : H b y) (cu : H c u) (dv : H d v)
    (link : ActiveLink Q a b c d) : ActiveLink Q x y u v := by
  obtain ⟨z,tz⟩ := m.2.1.1 t
  have yz := (m.2.2 by' tz).mp bt
  obtain ⟨_,_,_,zero,l,_⟩ := (bare x y z).mp yz
  exact affine_motion_images m cu dv link (fun _ _ ag bh =>
    projection_rename l (fun h => zero z ((h z).mp yz))
      (affine_motion_row m ax ag) (affine_motion_row m by' bh))

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret


/-- Multiplication by a live scalar preserves and reflects addition
    exactly for a live increment, even if the other two rows are unknown. -/
theorem affine_distribute (ee : Q e e) (ea : Contact.A Q e a) (ai : Q a i) :
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    ∀ x y z u v w t, Q x t → mul a x u → mul a y v → mul a z w →
      (add x y z ↔ add u v w) := by
  intro add mul x y z u v w t xt xu yv zw
  obtain ⟨R,r,name,_⟩ := pencil_transport bare ret ee ea ⟨i,ai⟩
  have act := pencil_product bare ret ee r name
  have p := views_paired (bare_symmetric bare) r
  have step := (act x u).mp xu
  have one := (act y v).mp yv
  have two := (act z w).mp zw
  constructor
  · rintro ⟨o,zero,l⟩
    obtain ⟨b,ob⟩ := p.1.1 o
    exact ⟨b,affine_motion_zero p zero ob,affine_motion_link bare p xt ob step one two l⟩
  rintro ⟨b,blank,l⟩
  obtain ⟨o,ob⟩ := p.1.2.1 b
  obtain ⟨j,tj⟩ := p.2.1.1 t
  have back := repeat_paired.mpr (rb_shift_back (repeat_paired.mp p))
  exact ⟨o,affine_motion_zero back blank ob,
    affine_motion_link bare back ((p.2.2 step tj).mp xt) ob step one two l⟩

#print axioms affine_motion_read
#print axioms affine_motion_row
#print axioms affine_motion_zero
#print axioms affine_motion_images
#print axioms affine_motion_link
#print axioms affine_distribute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
