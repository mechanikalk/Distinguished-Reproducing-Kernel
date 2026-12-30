import BMoHigh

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

/-- Since b+1 = k+k, n times n^b is precisely (n²)^k. -/
theorem bmo_square (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (lk : IntrinsicSum Q l e k) (sum : IntrinsicSum Q l k b)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n s) (nq : rpow_at Q e o n b q)
    (np : am_mul Q e o n q p) : rpow_at Q e o s k p := by
  obtain ⟨i,kk⟩ := (an_group w).reversible.toProbeSum.total k k
  obtain ⟨u,nu,_⟩ := bmo_pow w hn (rc_succ hl lk)
  have bi := defect_assoc w (an_swap w sum) lk kk
  exact (rpow_product w nn nu nu).mpr
    ((rpow_add_iff w nu nu kk).mp (rpow_succ nq bi np))

/-- The density test uses the fixed multiplier A g c where A = p^k
    and g = k^k. It pays the full power cost at the original endpoint. -/
theorem bmo_budget (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (lk : IntrinsicSum Q l e k) (sum : IntrinsicSum Q l k b)
    (hp : rc_count Q e o p) (hn : rc_count Q e o n) (hv : rc_count Q e o v)
    (hc : rc_count Q e o c) (kg : rpow_at Q e o k k g) (pA : rpow_at Q e o p k A)
    (gc : am_mul Q e o g c a) (Aa : am_mul Q e o A a t) (tv : am_mul Q e o t v i)
    (le : Within Q e o i n) (nq : rpow_at Q e o n b q)
    (cq : am_mul Q e o c q h) (gh : am_mul Q e o g h d) (vd : am_mul Q e o v d y)
    (cap : BMoCap Q e o k x y) (px : am_mul Q e o p x z) (nn : am_mul Q e o n n s) :
    Within Q e o z s := by
  obtain ⟨m,u,hm,xm,mu,uy⟩ := cap
  have hq := bmo_count w hn nq
  have hA := bmo_count w hp pA
  have ha := count_mul w (bmo_count w (rc_succ hl lk) kg) hc gc
  have hi := count_mul w (count_mul w hA ha Aa) hv tv
  obtain ⟨r,_,va⟩ := cd_mul w hv ha
  have Ar := packet_commute w va Aa (aq_comm w tv (cd_axis w hv))
  have rq := am_compose w va (am_compose w gc cq gh) vd
  obtain ⟨j,_,iq⟩ := cd_mul w hi hq
  have Ay := bhc_assoc w Ar rq iq
  obtain ⟨f',_,nq'⟩ := cd_mul w hn hq
  obtain ⟨l',_,Au⟩ := cd_mul w hA (bmo_count w hm mu)
  obtain ⟨m',hm',pm⟩ := cd_mul w hp hm
  have jf := be_mono w hq le (aq_comm w iq (cd_axis w hq)) (aq_comm w nq' (cd_axis w hq))
  exact within_trans w (be_mono w hp xm px pm)
    (bmo_order w hm' (count_mul w hn hn nn) hl lk ((rpow_product w pm pA mu).mpr Au)
      (bmo_square w hl lk sum hn nn nq nq') (within_trans w (be_mono w hA uy Au Ay) jf))

#print axioms bmo_square
#print axioms bmo_budget
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
