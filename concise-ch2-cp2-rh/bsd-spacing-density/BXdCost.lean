import BXdMix
import BXdStrict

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
variable {E₀ : X → Prop}

/-- A unit entry pays at least t times the square allowance. -/
theorem bxd_cost (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hb : rc_count Q e o b) (hg : rc_count Q e o g)
    (tb : am_mul Q e o t b a) (row : BXdMix Q e o t b g i y) :
    rc_count Q e o y ∧ (SameRow Q i e → Within Q e o a y) := by
  obtain ⟨q,z,u,v,dq,dz,qb,zg,uv⟩ := row
  have hq : rc_count Q e o q := dq.elim (fun h => h.2.1) (fun h => rc_null h.2)
  have hz : rc_count Q e o z := dz.elim
    (fun h => count_move w (count_one w) (am_rev h.2)) (fun h => rc_null h.2)
  have hv := count_mul w hz hg zg
  refine ⟨count_add w (count_mul w hq hb qb) hv uv,?_⟩
  intro ie
  have dt : CountDvd Q e o i t :=
    ⟨t,ht,am_move w am_one_left (am_rev ie) am_refl am_refl⟩
  have iq := (dq.resolve_right (fun h => h.1 dt)).2.2
  have tq := am_congr w iq am_one_left ie am_refl
  exact ⟨v,hv,(ag_rows w (am_congr w qb tb (am_rev tq) am_refl) am_refl am_refl).mp uv⟩

/-- Only a nonunit divisor of this very period can contribute to the
    difference. Its two interpolation indices are strictly earlier. -/
theorem bxd_pay (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hm : rc_count Q e o m)
    (hr : rc_count Q e o r) (hc : rc_count Q e o c)
    (test : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → Smaller Q e o i n →
      BOTotal Q e o F i u → BEBox Q e o m r i u ∨
        ∀ y, am_mul Q e o m u y → Box Q e o y c)
    (tm : am_mul Q e o t m k) (sq : am_mul Q e o n n a) (ra : am_mul Q e o r a b)
    (cn : am_mul Q e o c n s) (ts : am_mul Q e o t s g)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dn : Within Q e o d n)
    (ne : ¬ SameRow Q d e) (dt : CountDvd Q e o d t)
    (row : BXdMix Q e o t b g d y)
    (read : BKAt Q e o F n d v) (kv : am_mul Q e o k v x) : Box Q e o x y := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hs := count_mul w hc hn cn
  obtain ⟨q,z,u,p,dq,dz,qb,zg,up⟩ := row
  obtain ⟨_,hq,dl⟩ := dq.resolve_right (fun h => h.1 dt)
  have ze := (dz.resolve_right (fun h => h.1 dt)).2
  have ug := (ag_rows w am_refl (am_congr w zg am_one_left ze am_refl) am_refl).mp up
  obtain ⟨j,hj,dm⟩ := cd_mul w hd hm
  obtain ⟨T,jv,_⟩ := am_total w (cd_axis w hj) v
  obtain ⟨Z,_,ds⟩ := cd_mul w hd hs
  obtain ⟨W,bz⟩ := plus b Z
  have bound := bxd_strict w data hm hc hr hn nn test hd nd dn ne read dm jv sq ra cn ds bz
  have qj := bhc_assoc w (aq_comm w dl (cd_axis w hq)) dm tm
  have qZ := bhc_assoc w (aq_comm w dl (cd_axis w hq)) ds ts
  obtain ⟨p,qw,_⟩ := am_total w (cd_axis w hq) W
  have yp := (an_group w).single ug (ag_distrib w bz qb qZ qw)
  exact bq_box_mul w (be_self w hq) bound (bhc_assoc w qj jv kv)
    (am_move w qw am_refl am_refl (am_rev yp))

#print axioms bxd_cost
#print axioms bxd_pay
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
