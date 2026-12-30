import BLFold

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- The two positive indices share the same test. A hit contributes
    the product of the two readings whenever their indices multiply
    to a divisor of the endpoint. -/
def BLPassCell (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (n m d v : X) : Prop :=
  ∃ k, am_mul Q e o m d k ∧
    ((CountDvd Q e o k n ∧ ∃ a b, G m a ∧ F d b ∧ am_mul Q e o a b v) ∨
      (¬ CountDvd Q e o k n ∧ SameRow Q v o))

theorem bl_pass_cells (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (hn : rc_count Q e o n) :
    (∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      BOData Q e o (BLPassCell Q e o F G n m)) ∧
    (∀ d, rc_count Q e o d → ¬ SameRow Q d o →
      BOData Q e o (fun m t => BLPassCell Q e o F G n m d t)) := by
  have get (m d : X) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
      (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
      ∃ v, BLPassCell Q e o F G n m d v := by
    obtain ⟨k,hk,md⟩ := cd_mul w hm hd
    rcases cd_decide w hk hn with hit|miss
    · obtain ⟨a,ma⟩ := coeff.1 m hm nm
      obtain ⟨b,db⟩ := data.1 d hd nd
      obtain ⟨v,ab,_⟩ := am_total w (am_star_axis w (whole_real w (coeff.2.1 m a hm nm ma))) b
      exact ⟨v,k,md,.inl ⟨hit,a,b,ma,db,ab⟩⟩
    exact ⟨o,k,md,.inr ⟨miss,am_refl⟩⟩
  have signed {m d v : X} (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
      (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
      (cell : BLPassCell Q e o F G n m d v) : Whole Q e o v := by
    obtain ⟨_,_,⟨_,a,b,ma,db,ab⟩|⟨_,vo⟩⟩ := cell
    · exact whole_mul w (coeff.2.1 m a hm nm ma) (data.2.1 d b hd nd db) ab
    exact .inl (rc_null vo)
  have same {m d x y u v : X} (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
      (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
      (mx : SameRow Q m x) (dy : SameRow Q d y)
      (l : BLPassCell Q e o F G n m d u) (r : BLPassCell Q e o F G n x y v) :
      SameRow Q u v := by
    obtain ⟨k,md,left⟩ := l
    obtain ⟨j,xy,right⟩ := r
    have kj := am_congr w md xy mx dy
    rcases left with ⟨hit,a,b,ma,db,ab⟩|⟨miss,uo⟩
    · rcases right with ⟨_,c,h,xc,yh,ch⟩|⟨no,_⟩
      · exact am_congr w ab ch (coeff.2.2 m x a c hm nm mx ma xc)
          (data.2.2 d y b h hd nd dy db yh)
      exact (no (cd_move w hit kj am_refl)).elim
    rcases right with ⟨yes,_⟩|⟨_,vo⟩
    · exact (miss (cd_move w yes (am_rev kj) am_refl)).elim
    exact am_trans uo (am_rev vo)
  exact ⟨fun m hm nm => ⟨fun d => get m d hm nm,fun _ _ => signed hm nm,
      fun _ _ _ _ hd nd => same hm nm hd nd am_refl⟩,
    fun d hd nd => ⟨fun m hm nm => get m d hm nm hd nd,fun _ _ hm nm => signed hm nm hd nd,
      fun _ _ _ _ hm nm mx => same hm nm hd nd mx am_refl⟩⟩

theorem bl_pass_turn (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (cell : BLPassCell Q e o F G n m d v) : BLPassCell Q e o G F n d m v := by
  obtain ⟨k,md,hit⟩ := cell
  refine ⟨k,aq_comm w md (cd_axis w hd),?_⟩
  rcases hit with ⟨yes,a,b,ma,db,ab⟩|miss
  · exact .inl ⟨yes,b,a,db,ma,aq_comm w ab (am_star_axis w (whole_real w (data.2.1 d b hd nd db)))⟩
  exact .inr miss

#print axioms BLPassCell
#print axioms bl_pass_cells
#print axioms bl_pass_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
