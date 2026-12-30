import BSpReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B s t x y u v : X} {F : X → X → Prop}

/-- Both coordinates must agree for an earlier mark to block this choice. -/
def BCuFresh (Q : X → X → Prop) (F : X → X → Prop) (x y : X) : Prop :=
  ∀ a b, F a b → SameRow Q x a → SameRow Q y b → False

/-- Keep the original marked cells, allowing both signs at one abscissa. -/
def BCuList (Q : X → X → Prop) (e o A B s : X) (F : X → X → Prop) : Prop :=
  ∀ R : X → (X → X → Prop) → Prop,
    (∀ i, SameRow Q i o → R i (fun _ _ => False)) →
    (∀ i j H x y, R i H → IntrinsicSum Q i e j → BUPoint Q e o A B x y →
      BCuFresh Q H x y → R j (BVInsert Q H x y)) → R s F

theorem bcu_empty (so : SameRow Q s o) :
    BCuList Q e o A B s (fun _ _ => False) :=
  fun _ base _ => base s so

theorem bcu_insert (prev : BCuList Q e o A B s F) (st : IntrinsicSum Q s e t)
    (pt : BUPoint Q e o A B x y) (new : BCuFresh Q F x y) :
    BCuList Q e o A B t (BVInsert Q F x y) :=
  fun R base step => step s t F x y (prev R base step) st pt new

theorem bcu_move (w : rw_marked Q e o f M D P)
    (pt : BUPoint Q e o A B x y) (xu : SameRow Q x u) (yv : SameRow Q y v) :
    BUPoint Q e o A B u v := by
  obtain ⟨⟨d,n,hd,nd,hn,dx⟩,⟨g,m,hg,ng,hm,gy⟩,r,a,b,c,k,
    ⟨l,xx,xl⟩,Ax,ra,bB,yy,ko⟩ := pt
  exact ⟨⟨d,n,hd,nd,hn,am_move w dx am_refl xu am_refl⟩,
    ⟨g,m,hg,ng,hm,am_move w gy am_refl yv am_refl⟩,r,a,b,c,k,
    ⟨l,am_move w xx xu xu am_refl,am_move w xl xu am_refl am_refl⟩,
    am_move w Ax am_refl xu am_refl,ra,bB,am_move w yy yv yv am_refl,ko⟩

theorem bcu_points (w : rw_marked Q e o f M D P)
    (path : BCuList Q e o A B s F) : ∀ x y, F x y → BUPoint Q e o A B x y := by
  refine path (fun _ G => ∀ a b, G a b → BUPoint Q e o A B a b)
    (fun _ _ _ _ bad => bad.elim) ?_
  rintro _ _ _ _ _ old _ pt _ a b (hit|⟨ax,by'⟩)
  · exact old a b hit
  exact bcu_move w pt (am_rev ax) (am_rev by')

/-- The pair test separates equal abscissas by their ordinates. Join
    its exceptions over the list before asking for a prime. -/
theorem bcu_avoid (w : rw_marked Q e o f M D P)
    (path : BCuList Q e o A B s F) (pt : BUPoint Q e o A B x y)
    (new : BCuFresh Q F x y) :
    BVOutside Q e o (fun p => ∀ t, BVCell Q e o p x y t → ¬ BVMarked Q e o p F t) := by
  refine path (fun _ G => BCuFresh Q G x y →
    BVOutside Q e o (fun p => ∀ t, BVCell Q e o p x y t → ¬ BVMarked Q e o p G t))
    ?_ ?_ new
  · intro _ _ _
    refine bv_all w ?_
    rintro _ _ _ _ ⟨_,_,bad,_⟩
    exact bad
  intro i j G a b ih _ other _ fresh
  have before := ih (fun u v hit => fresh u v (.inl hit))
  have last := (bv_pair w pt other).resolve_left
    (fun same => fresh a b (.inr ⟨am_refl,am_refl⟩) same.1 same.2)
  refine bv_map (bv_join w before last) ?_
  rintro _ _ ⟨earlier,apart⟩ t cell ⟨u,v,old|⟨ua,vb⟩,seen⟩
  · exact earlier t cell ⟨u,v,old,seen⟩
  exact apart t cell (bv_cell_move w seen ua vb am_refl)

theorem bcu_remove (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (path : BCuList Q e o A B s F) (pt : BUPoint Q e o A B x y)
    (new : BCuFresh Q F x y) :
    BVOutside Q e o (fun p => ∀ N, BVTally Q e o A B p F N →
      ∃ R, BVTally Q e o A B p (BVInsert Q F x y) R ∧ IntrinsicSum Q R e N) := by
  refine bv_map (bv_join w (bv_seen w hA hB pt) (bcu_avoid w path pt new)) ?_
  rintro p hp ⟨yes,no⟩ N ⟨m,a,r,pp,read,ae⟩
  obtain ⟨t,cell,ht,nt,tm,hit⟩ := yes m pp
  have seen : BQSeen Q e o (BVLeft Q e o A B p F) m t :=
    ⟨ht,nt,tm,hit,no t cell⟩
  obtain ⟨b,l,rest,be⟩ := bt_take w read (fun _ _ => bv_left_move w) seen
  exact ⟨a,⟨m,b,l,pp,bv_scan rest (bv_cut w hp pp cell),be⟩,ae⟩

/-- Outside one finite exception the projective count loses exactly
    the number of distinct rational pairs marked on this equation. -/
theorem bcu_loss (w : rw_marked Q e o f M D P) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (path : BCuList Q e o A B s F) : BVLoss Q e o A B s F := by
  refine (path (fun i G => BCuList Q e o A B i G ∧ BVLoss Q e o A B i G) ?_ ?_).2
  · intro i io
    exact ⟨bcu_empty io,bv_all w (fun _ _ N total =>
      ⟨N,bv_first total,(rc_add_zero w io).mpr am_refl⟩)⟩
  rintro i j G x y ⟨prev,loss⟩ ij pt fresh
  refine ⟨bcu_insert prev ij pt fresh,bv_map (bv_join w loss (bcu_remove w hA hB prev pt fresh)) ?_⟩
  rintro p _ ⟨old,remove⟩ N total
  obtain ⟨S,before,si⟩ := old N total
  obtain ⟨R,after,re⟩ := remove S before
  exact ⟨R,after,az_rotate w re (an_swap w ij) si⟩

#print axioms BCuFresh
#print axioms BCuList
#print axioms bcu_empty
#print axioms bcu_insert
#print axioms bcu_move
#print axioms bcu_points
#print axioms bcu_avoid
#print axioms bcu_remove
#print axioms bcu_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
