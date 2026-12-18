import RHBiSpan


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F U V W Z : X × X}
variable {ι : Type} {I J : ι → Prop} {α β : ι} {Y : ι → X × X}
variable {H G : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X → Prop}

/-- Decide the finite list of zero readings, producing a successful
    probe in the other case. The ambient index type needs no equality test. -/
theorem bi_probe (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ra : Aligned Q e A.1) (sign : Bool) :
    (∀ i, I i → hs_form Q e o sign A (Y i) o) ∨
    ∃ i b, I i ∧ hs_form Q e o sign A (Y i) b ∧ ¬ SameRow Q b o := by
  refine sum (fun J _ => (∀ i, J i → Aligned Q e (Y i).1) →
    (∀ i, J i → hs_form Q e o sign A (Y i) o) ∨
    ∃ i b, J i ∧ hs_form Q e o sign A (Y i) b ∧ ¬ SameRow Q b o)
    (fun _ => .inl (fun _ h => h.elim)) ?_ ry
  intro J F i ih _ ax
  rcases ih (fun j hj => ax j (.inl hj)) with z|⟨j,b,hj,v,nz⟩
  · obtain ⟨b,v⟩ := hs_total w sign ra (ax i (.inr rfl)) A.2 (Y i).2
    rcases hs_row_cases w b o with bz|nz
    · apply Or.inl
      rintro j (hj|rfl)
      · exact z j hj
      exact (hs_zero w v).mp bz
    exact .inr ⟨i,b,.inr rfl,v,nz⟩
  exact .inr ⟨j,b,.inl hj,v,nz⟩

/-- Any nonzero vector in a span with zero radical admits a unit probe.
    This includes isotropic vectors inside a nondegenerate indefinite span. -/
theorem bi_unit (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (nr : ∀ A, ¬ PacketRadical Q e o sign I Y A)
    (ha : PacketSpan Q e o I Y A) (nz : ¬ (SameRow Q A.1 o ∧ SameRow Q A.2 o)) :
    ∃ B, PacketSpan Q e o I Y B ∧ hs_form Q e o sign B A e := by
  have ra := bi_axis w ry ha
  rcases bi_probe w sum ry ra sign with z|⟨i,b,hi,v,nb⟩
  · exact (nr A ⟨nz,ha,(packet_perp w ra).mp z⟩).elim
  obtain ⟨c,rc,bc,_⟩ := am_star_total w (hs_axis w v)
  have nc : ¬ SameRow Q c o := fun h => nb ((aq_star_zero w bc).mp h)
  obtain ⟨k,d,rk⟩ := hs_div_total w am_unit rc
  obtain ⟨a,aa,_⟩ := am_total w rk (Y i).1
  obtain ⟨x,xx,_⟩ := am_total w rk (Y i).2
  exact ⟨(a,x),bi_scale (bi_col hi) (k:=k) ⟨aa,xx⟩,
    hs_first w (hs_swap w v bc) aa xx ((hs_div_exact w rc nc).mp d)⟩

/-- Subtract the component detected by B, using its unit pairing with C. -/
theorem bi_remove (w : rw_marked Q e o f M D P) (ha : PacketSpan Q e o I Y A)
    (hc : PacketSpan Q e o I Y C) (ra : Aligned Q e A.1)
    (cb : hs_form Q e o sign C B e) :
    ∃ k U V, hs_smul Q e o k C U ∧ IntrinsicSum Q U.1 V.1 A.1 ∧
      IntrinsicSum Q U.2 V.2 A.2 ∧ PacketSpan Q e o I Y V ∧ hs_form Q e o sign V B o := by
  obtain ⟨k,ab⟩ := hs_total w sign ra (hs_args w cb).2 A.2 B.2
  have rk := hs_axis w ab
  obtain ⟨a,aa,_⟩ := am_total w rk C.1
  obtain ⟨x,xx,_⟩ := am_total w rk C.2
  obtain ⟨b,bd⟩ := (an_group w).reversible.onto a A.1
  obtain ⟨y,yv⟩ := (an_group w).reversible.onto x A.2
  have m : hs_smul Q e o k C (a,x) := ⟨aa,xx⟩
  exact ⟨k,(a,x),(b,y),m,bd,yv,bi_diff w (bi_scale hc m) bd yv ha,
    hs_minus_left w ab (hs_first w cb aa xx (am_one_right w rk)) bd yv
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) k).2⟩

#print axioms bi_probe
#print axioms bi_unit
#print axioms bi_remove
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
