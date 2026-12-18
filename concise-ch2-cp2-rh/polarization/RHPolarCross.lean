import RHPolarPair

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

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret
variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

/-- Subtract the two diagonal entries from the diagonal of the sum.
    The resulting row works simultaneously for every representation of
    both mixed entries. Neither mixed entry is required to exist. -/
theorem polar_cross (zero : Origin Q o) (ee : Q e e) (x y : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∃ h, Contact.A Q e h ∧ ∀ z w, value x y z → value y x w → ActiveLink Q o z w h := by
  intro value
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have hit : ∃ i j, Q i j := ⟨e,e,ee⟩
  have swap {i j k l : X} (h : ActiveLink Q i j k l) :=
    affine_interchange bare live hit total h
  obtain ⟨p,xy⟩ := affine_total bare live hit total zero x y
  obtain ⟨a,xx,_⟩ := polar_norm bare ret total ee x
  obtain ⟨b,yy,_⟩ := polar_norm bare ret total ee y
  obtain ⟨n,pp,_⟩ := polar_norm bare ret total ee p
  obtain ⟨d,nd⟩ := affine_difference bare live hit total zero n a
  obtain ⟨h,dh⟩ := affine_difference bare live hit total zero d b
  have ad := active_rev (projection_flip nd)
  have bh := active_rev (projection_flip dh)
  have axis {i j l : X} (ij : ActiveLink Q o i j l)
      (ei : Contact.A Q e i) (el : Contact.A Q e l) :=
    polar_axis_link bare live total ee (active_rev (swap ij)) ei el
      (polar_zero_axis zero e)
  have ed := axis (swap ad) xx.1 pp.1
  refine ⟨h,axis (swap bh) yy.1 ed,?_⟩
  intro z w zx wy
  obtain ⟨u,aw⟩ := affine_total bare live hit total zero a w
  obtain ⟨v,zb⟩ := affine_total bare live hit total zero z b
  obtain ⟨r,ur⟩ := affine_total bare live hit total zero u v
  have first := polar_first bare ret total zero ee
  have pr := polar_second bare ret total zero ee p x y p u v r xy ur
    (first x x y p a w u xy aw xx wy) (first y x y p z b v xy zb zx yy)
  have rn := pencil_value_unique bare ret ee p p r n pr pp
  have un := active_join ur (affine_exact bare live hit total (affine_rename bare live hit am_refl rn))
  have wd := swap (active_join (active_rev aw) (swap ad))
  have wo := swap (active_join wd (active_rev (swap un)))
  have hz := swap (active_join (active_rev (swap bh)) (swap zb))
  exact swap (projection_flip (active_join wo (active_rev hz)))

/-- Orthogonal nonblank inputs cannot have opposite squared norms. -/
theorem polar_nonnull (zero : Origin Q o) (ee : Q e e) (ff : Q f f)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t) (ex : Contact.A Q e x)
    (neg : ActiveLink Q o e n o) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ¬ value x x n := by
  intro value xx
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have hit : ∃ i j, Q i j := ⟨e,e,ee⟩
  have xf := (pencil_level_zero sym zero e x f).mp
    (fun ⟨_,r,h⟩ => polar_orthogonal bare ret ff off ex (.inl am_refl) (polar_adj bare r) h)
  have fx := (pencil_level_zero sym zero e f x).mp
    (fun ⟨_,r,h⟩ => polar_orthogonal bare ret ff off ex (.inl am_refl) r h)
  obtain ⟨p,fxp⟩ := affine_total bare live hit total zero f x
  have first := polar_first bare ret total zero ee
  have pf := first f f x p e o e fxp (fun _ _ => Iff.rfl)
    ((pencil_level_one bare ret ee f f).mp ff) xf
  have px := first x f x p o n n fxp
    (affine_interchange bare live hit total (a:=o) (b:=n) (c:=o) (d:=n)
      (fun _ _ => Iff.rfl)) fx xx
  have pp := polar_second bare ret total zero ee p f x p e n o fxp neg pf px
  obtain ⟨z,norm,nz⟩ := polar_norm bare ret total ee p
  have zo := pencil_value_unique bare ret ee p p z o norm pp
  have blank := nz.mp (fun i zi => zero i ((zo i).mp zi))
  exact blank f (sym _ _ ((pencil_level_one bare ret ee p f).mpr pf))

#print axioms polar_cross
#print axioms polar_nonnull
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
