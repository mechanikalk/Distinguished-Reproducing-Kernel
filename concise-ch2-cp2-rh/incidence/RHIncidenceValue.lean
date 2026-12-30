import RHIncidenceOperations
import RHIncidenceCriterion
import RHClearing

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A solved table also extends the local path at a mark on the
    presentation without diagonal contacts. -/
theorem incidence_image (w : rw_marked Q e o f M D P) (ea : ContactPath Q e a e a) :
    ∃ b, PathReturn Q e a b := by
  have ne : ¬ Origin Q e := fun z => am_one_live w ((am_is_zero w).mp z)
  have na : ¬ Origin Q a := by
    intro z
    rcases ea.2 with ⟨zero,_⟩|⟨_,_,⟨_,_,s,_,_,_,h,_⟩,_⟩
    · exact ne zero
    exact z s h
  obtain ⟨_,_,p,hit⟩ := rsl_orbit w ne na (frame_direction.mp
    ((ea.1 e).mp (.inl (fun _ => Iff.rfl))))
  obtain ⟨b,eb⟩ := p.2.1.1 e
  exact ⟨b,incidence_return.mpr
    (incidence_pair w.1 (incidence_identity w) (repeat_paired.mpr p) hit eb)⟩

theorem incidence_read (w : rw_marked Q e o f M D P) :
    Contact.Match Q x y u v ↔ PathMatch Q e x y u v :=
  incidence_compare (incidence_identity w) (fun _ => incidence_image w)

/-- The reference comparison is precisely the intrinsic pairing. -/
theorem incidence_value (w : rw_marked Q e o f M D P) :
    PathValue Q e x y a ↔ ap_value Q e o x y a := by
  constructor
  · rintro ⟨ea,m⟩
    apply (matches_value w (frame_direction.mp ea)).mp
    intro H G p t b et yb
    have eq := ((incidence_read w).mpr m) H G
      (repeat_paired.mpr (am_exact w p)) b t yb et
    exact ⟨fun h => w.1 _ _ (eq.mp (w.1 _ _ h)),fun h => w.1 _ _ (eq.mpr (w.1 _ _ h))⟩
  intro h
  refine ⟨frame_direction.mpr h.1,(incidence_read w).mp ?_⟩
  intro H G p b t yb et
  have eq := (matches_value w h.1).mpr h H G (pmv_of (repeat_paired.mp p)) t b et yb
  exact ⟨fun h => w.1 _ _ (eq.mp (w.1 _ _ h)),fun h => w.1 _ _ (eq.mpr (w.1 _ _ h))⟩

/-- A common reading is transported by the comparison of two cells.
    This equivalence includes silent readings. -/
theorem incidence_cell (w : rw_marked Q e o f M D P)
    (h : ap_value Q e o t x a) :
    PathMatch Q e x t r u ↔ ap_value Q e o u r a := by
  have m := incidence_read (x:=x) (y:=t) (u:=r) (v:=u) w
  have tx := (incidence_value w).mpr h
  have hit := (incidence_read w).mpr tx.2
  constructor
  · intro z
    exact (incidence_value w).mp ⟨tx.1,(incidence_read w).mp
      (raw_chain (raw_flip (m.mpr z)) hit)⟩
  intro ur
  have out := (incidence_value w).mpr ur
  exact m.mp (raw_chain hit (raw_flip ((incidence_read w).mpr out.2)))

/-- Multiplication, including the zero case, needs only two shared
    contacts. Its second argument need not lie on the reference axis. -/
theorem incidence_mul (w : rw_marked Q e o f M D P) :
    PathMul Q e a x y ↔ am_mul Q e o a x y := by
  constructor
  · rintro (⟨za,zy⟩|⟨ea,xy⟩)
    · exact .inl ⟨(am_is_zero w).mp za,(am_is_zero w).mp zy⟩
    obtain ⟨_,r⟩ := incidence_image w ea
    exact am_of (repeat_paired.mp (incidence_return.mp r)) ea xy
  rintro (⟨za,zy⟩|⟨H,G,p,ea,xy⟩)
  · exact .inl ⟨(am_is_zero w).mpr za,(am_is_zero w).mpr zy⟩
  have pair := repeat_paired.mpr (am_exact w p)
  have all := incidence_identity w
  exact .inr ⟨incidence_lift pair ea ea (all e),incidence_lift pair ea xy (all x)⟩

#print axioms incidence_image
#print axioms incidence_read
#print axioms incidence_value
#print axioms incidence_cell
#print axioms incidence_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
