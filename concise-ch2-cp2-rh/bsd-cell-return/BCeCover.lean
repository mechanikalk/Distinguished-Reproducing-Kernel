import BCeTrial
import BCeTransfer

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

theorem bce_cover (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (points : BCuList Q e o A B i F) :
    ∃ r, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧
      ∀ x y, F x y → BCeIn Q e o r x y := by
  have plus := (an_group w).reversible.toProbeSum.total
  refine points (fun _ H => ∃ r, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧
    ∀ x y, H x y → BCeIn Q e o r x y) ?_ ?_
  · intro _ _
    obtain ⟨a,ha,aa⟩ := bce_box w hA
    obtain ⟨b,hb,bb⟩ := bce_box w hB
    obtain ⟨r,ab⟩ := plus a b
    exact ⟨r,count_add w ha hb ab,be_extent w ⟨b,hb,ab⟩ aa,
      be_extent w ⟨a,ha,an_swap w ab⟩ bb,fun _ _ h => h.elim⟩
  rintro _ _ _ _ _ ⟨r,hr,ar,br,prev⟩ _ pt _
  obtain ⟨s,hs,pair⟩ := bce_clear w pt.1 pt.2.1
  obtain ⟨u,rs⟩ := plus r s
  have ru : Within Q e o r u := ⟨s,hs,rs⟩
  refine ⟨u,count_add w hr hs rs,be_extent w ru ar,be_extent w ru br,?_⟩
  rintro a b (old|⟨ax,by'⟩)
  · exact bce_extend w ru (prev a b old)
  exact bce_extend w ⟨r,hr,an_swap w rs⟩ (bce_move w pair (am_rev ax) (am_rev by'))

theorem bce_candidates (points : BCuList Q e o A B i F)
    (inside : ∀ x y, F x y → BCeIn Q e o r x y) : BCeList Q e o r i F := by
  refine points (fun j H => (∀ x y, H x y → BCeIn Q e o r x y) → BCeList Q e o r j H)
    (fun _ jo _ _ base _ => base _ jo) ?_ inside
  intro j k H x y prev jk _ fresh all R base step
  exact step j k H x y (prev (fun a b old => all a b (.inl old)) R base step)
    jk (all x y (.inr ⟨am_refl,am_refl⟩)) fresh

theorem bce_full (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (points : BCuList Q e o A B i F)
    (inside : ∀ x y, F x y → BCeIn Q e o r x y) : BCeTally Q e o A B p F i := by
  obtain ⟨m,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨s,marks,_⟩ := bce_marks w hr hp wide pp (bce_candidates points inside)
  refine ⟨m,s,pp,bv_scan marks (fun t => ⟨fun mark => ⟨?_,mark⟩,fun both => both.2⟩)⟩
  obtain ⟨x,y,xy,cell⟩ := mark
  exact bv_hit w (be_integer w ar) (be_integer w br) hp (bcu_points w points x y xy) cell

#print axioms bce_cover
#print axioms bce_candidates
#print axioms bce_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
