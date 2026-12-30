import BLongReturn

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

/-- A zero ordinate leaves no other ordinate above that row. -/
theorem broot_blank (w : rw_marked Q e o f M D P) (root : BUPoint Q e o A B x o)
    (pt : BUPoint Q e o A B x y) : SameRow Q y o := by
  obtain ⟨_,_,a,b,c,d,g,⟨_,xx,xa⟩,ax,ab,cb,oo,go⟩ := root
  obtain ⟨_,_,j,k,l,m,u,⟨_,xx',xj⟩,ax',jk,lb,yy,uo⟩ := pt
  have aj := am_congr w xa xj am_refl (am_congr w xx xx' am_refl am_refl)
  have bk := am_congr w ax ax' am_refl am_refl
  have cl := (an_group w).single ((ag_rows w aj bk am_refl).mp ab) jk
  have dm := (an_group w).single ((ag_rows w cl am_refl am_refl).mp cb) lb
  have gu := am_trans ((rc_add_zero w am_refl).mp go)
    (am_trans dm (am_rev ((rc_add_zero w am_refl).mp uo)))
  have zero := am_trans (am_rev gu) ((am_zero w oo).mpr (.inl am_refl))
  exact ((am_zero w yy).mp zero).elim (fun h => h) (fun h => h)

/-- A line applied twice at a root cannot add a different row.
    A different row would give a returning secant at zero ordinate. -/
theorem broot_line (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (root : BUPoint Q e o A B a o) (xa : SameRow Q x a) (ya : SameRow Q y a)
    (line : BULine Q e o A B x y z) : SameRow Q z a := by
  rcases hs_row_cases w z a with za|ne
  · exact za
  obtain ⟨m,d,s,t,rm,rd,⟨u,r,pt,mx,rw'⟩,_,⟨v,k,last,mz,kd⟩,xy,sz,mm⟩ := line
  have ao := broot_blank w root (bcu_move w pt xa am_refl)
  have sum := (ag_rows w xa ya am_refl).mp xy
  obtain ⟨l,az⟩ := (an_group w).reversible.toProbeSum.total a z
  have la := an_swap w (az_rotate w sum az sz)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have hit : BPLineAt Q e o o m d a o :=
    ⟨x,r,(ag_rows w xa am_refl am_refl).mp (zero x).2,
      mx,(ag_rows w am_refl am_refl ao).mp rw'⟩
  have chord : BCuChord Q e o A B a o z v a o m d :=
    ⟨root,last,root,rm,rd,hit,⟨z,k,(zero z).2,mz,kd⟩,hit,l,t,az,la,mm⟩
  exact (bcu_anchor w hA hB mask nh chord (fun h => ne (am_rev h)) (zero o).2
    am_refl am_refl).elim

/-- Any zero-ordinate point on a nonsingular member generates just
    its own row and fails as a first independent direction. -/
theorem broot_stop (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (root : BUPoint Q e o A B a o) :
    (∀ x, BUSpan Q e o A B (fun _ => False) a x ↔ SameRow Q x a) ∧
    ¬ BUFree Q e o A B (fun _ => False) a := by
  have closed : BUClosed Q e o A B (fun x => SameRow Q x a) :=
    ⟨fun _ xa => bu_live_move w ⟨o,root⟩ (am_rev xa),
      fun _ _ xa xy => am_trans (am_rev xy) xa,fun _ _ _ => broot_line w hA hB mask nh root⟩
  have only : ∀ x, BUSpan Q e o A B (fun _ => False) a x → SameRow Q x a :=
    fun _ got => got _ closed (fun _ h => h.elim) am_refl
  refine ⟨fun x => ⟨only x,fun xa H ok _ hit => ok.2.1 a x hit (am_rev xa)⟩,?_⟩
  intro free
  obtain ⟨y,ay,_,no⟩ := free.2 a bu_seed free.1
  exact no (fun _ ok _ hit => ok.2.1 y a hit (only y ay))

#print axioms broot_blank
#print axioms broot_line
#print axioms broot_stop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
