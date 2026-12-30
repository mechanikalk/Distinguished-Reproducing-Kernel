import RHPointScale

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
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

/-- Incidence with every homogeneous probe. The predicate makes no
    reference to scalar multiples or to normalized measurements. -/
def SamePolar (Q : X → X → Prop) (e o : X) (sign : Bool) (a x b y : X) : Prop :=
  ∀ c z, hs_pair Q e o sign c z a x o ↔ hs_pair Q e o sign c z b y o

/-- A point orthogonal to all three recovered axes is zero. Otherwise
    one of them supplies a nonzero evaluation, even on the null cone. -/
theorem polar_pivot (w : rw_marked Q e o f M D P) (sign : Bool) (ra : Aligned Q e a) (x : X) :
    (SameRow Q a o ∧ SameRow Q x o) ∨
      ∃ c z r, hs_pair Q e o sign c z a x r ∧ ¬ SameRow Q r o := by
  obtain ⟨i,ax⟩ := hs_total w sign am_unit ra o x
  obtain ⟨j,bx⟩ := hs_total w sign (am_null w) ra e x
  obtain ⟨k,cx⟩ := hs_total w sign (am_null w) ra f x
  rcases ro_cases w i with io|ni
  · rcases ro_cases w j with jo|nj
    · rcases ro_cases w k with ko|nk
      · exact .inl (hs_frame_zero w (U := (a,x)) (hs_basis_frame w sign)
          (hs_swap w ((hs_zero w ax).mp io) am_star_zero)
          (hs_swap w ((hs_zero w bx).mp jo) am_star_zero)
          (hs_swap w ((hs_zero w cx).mp ko) am_star_zero))
      exact .inr ⟨o,f,k,cx,nk⟩
    exact .inr ⟨o,e,j,bx,nj⟩
  exact .inr ⟨e,o,i,ax,ni⟩

/-- Subtract from U a multiple of the pivot C. The remainder has
    zero evaluation at X and therefore also at Y. -/
theorem polar_factor (w : rw_marked Q e o f M D P)
    (same : SamePolar Q e o sign a x b y)
    (cx : hs_pair Q e o sign c z a x r) (nr : ¬ SameRow Q r o)
    (cy : hs_pair Q e o sign c z b y s) (kr : am_mul Q e o k r s)
    (ux : hs_pair Q e o sign d u a x i) (ki : am_mul Q e o k i j) :
    hs_pair Q e o sign d u b y j := by
  have group := an_group w
  obtain ⟨l,lr⟩ := ap_divide w (hs_axis w cx) (hs_axis w ux) nr
  obtain ⟨g,lc,_⟩ := am_total w (ad_axis w lr) c
  obtain ⟨v,lz,_⟩ := am_total w (ad_axis w lr) z
  obtain ⟨h,gh⟩ := group.reversible.onto g d
  obtain ⟨t,vt⟩ := group.reversible.onto v u
  have rh := az_diff_axis w (am_closed w lc (hs_args w cx).1) (hs_args w ux).1 gh
  obtain ⟨m,tx⟩ := hs_total w sign rh (hs_args w cx).2 t x
  obtain ⟨_,im⟩ := group.reversible.toProbeSum.total i m
  have mo := group.cancel im (group.reversible.toProbeSum.zero group.origin i).2
    (hs_unique w (hs_add w (hs_first w cx lc lz lr) tx gh vt im) ux)
  have ty := (same h t).mp ((hs_zero w tx).mp mo)
  obtain ⟨_,ls,_⟩ := am_total w (ad_axis w lr) s
  have lj := am_move w ls am_refl am_refl (az_actions w (ap_star_add w) kr ls lr ki)
  exact hs_add w (hs_first w cy lc lz lj) ty gh vt
    (group.reversible.toProbeSum.zero group.origin j).2

theorem polar_of_multiple (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (nk : ¬ SameRow Q k o)
    (ka : am_mul Q e o k a b) (kx : am_mul Q e o k x y) :
    SamePolar Q e o sign a x b y := by
  obtain ⟨l,rl,kl,_⟩ := am_star_total w (ad_axis w ka)
  intro c z
  refine ⟨fun h => hs_second w h kl ka kx (am_zero_right w rl),?_⟩
  intro cy
  obtain ⟨i,cx⟩ := hs_total w sign (hs_args w cy).1 ra z x
  obtain ⟨_,li,_⟩ := am_total w rl i
  have zero := hs_unique w (hs_second w cx kl ka kx li) cy
  exact (hs_zero w cx).mp (((am_zero w li).mp zero).resolve_left
    (fun lo => nk ((aq_star_zero w kl).mp lo)))

/-- The entire contact column determines exactly a projective
    representative. This includes zero and signed null representatives. -/
theorem polar_row_iff (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    SamePolar Q e o sign a x b y ↔
      ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (a,x) (b,y) := by
  refine ⟨?_,?_⟩
  · intro same
    rcases polar_pivot w sign ra x with ⟨ao,xo⟩|⟨c,z,r,cx,nr⟩
    · have xy := hs_compare w sign (U:=(a,x)) (V:=(b,y)) ra rb (by
        intro C rc
        obtain ⟨_,h⟩ := hs_total w sign rc ra C.2 x
        have zero := hs_second w h am_star_zero
          (am_move w am_zero_left am_refl am_refl (am_rev ao))
          (am_move w am_zero_left am_refl am_refl (am_rev xo)) am_zero_left
        exact ⟨o,zero,(same C.1 C.2).mp zero⟩)
      exact ⟨e,am_one_live w,hs_exact_name xy.1,hs_exact_name xy.2⟩
    obtain ⟨s,cy⟩ := hs_total w sign (hs_args w cx).1 rb z y
    obtain ⟨k,kr⟩ := ap_divide w (hs_axis w cx) (hs_axis w cy) nr
    have nk : ¬ SameRow Q k o := fun ko => nr ((hs_zero w cx).mpr
      ((same c z).mpr ((hs_zero w cy).mp ((am_zero w kr).mpr (.inl ko)))))
    obtain ⟨l,rl,kl,_⟩ := am_star_total w (ad_axis w kr)
    obtain ⟨p,la,_⟩ := am_total w rl a
    obtain ⟨v,lx,_⟩ := am_total w rl x
    have eq := hs_compare w sign (U:=(p,v)) (V:=(b,y)) (am_closed w la ra) rb (by
      intro B rc
      obtain ⟨i,ux⟩ := hs_total w sign rc ra B.2 x
      obtain ⟨j,ki,_⟩ := am_total w (ad_axis w kr) i
      exact ⟨j,hs_second w ux (am_star_rev w kl) la lx ki,polar_factor w same cx nr cy kr ux ki⟩)
    exact ⟨l,fun lo => nk ((aq_star_zero w kl).mp lo),am_move w la am_refl am_refl eq.1,
      am_move w lx am_refl am_refl eq.2⟩
  rintro ⟨_,nk,ka,kx⟩
  exact polar_of_multiple w ra nk ka kx

/-- The signed reading descends on the incidence columns. If either
    signed norm vanishes, both normalized graphs are empty. -/
theorem polar_read_iff (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (ac : SamePolar Q e o sign a x c u) (bd : SamePolar Q e o sign b y d v) :
    hs_read Q e o sign a x b y q t ↔ hs_read Q e o sign c u d v q t := by
  obtain ⟨_,nl,la,lx⟩ := (polar_row_iff w ra rc).mp ac
  obtain ⟨_,nm,mb,my⟩ := (polar_row_iff w rb rd).mp bd
  exact hs_projective w nl nm la lx mb my

#print axioms polar_pivot
#print axioms polar_factor
#print axioms polar_of_multiple
#print axioms polar_row_iff
#print axioms polar_read_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
