import OPNestThin

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Read every hit of the selected stride back on the unit column. -/
theorem op_nest_read {F : X} (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hf : rc_count Q e o F) (nf : ¬ SameRow Q F o)
    (df : CountDvd Q e o d F) (bf : Smaller Q e o b F)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (hq : rc_count Q e o q) (hit : OPNestHit Q e o F k v p q) :
    OPNestRead Q e o d b p q := by
  obtain ⟨hp,vp,i,x,a,n,band,fi,xx,ae,pq⟩ := hit
  have hx := count_mul w hf band.1 fi
  have fx : CountDvd Q e o F x := ⟨i,band.1,fi⟩
  have xp := op_limit_strict w hx hp.1 (within_trans w (op_within_mul w hf band.2.2 fi fk) uv) vp
  have bx := (op_bound w hx hb).resolve_left fun xb =>
    read_no_back w bf (within_trans w (divisor_within w hf (aq_live w fi nf band.2.1) fx) xb)
  exact ⟨hp,hq,x,a,n,hx,bx,cd_trans w df fx,xp,xx,ae,pq⟩

/-- In one block, each nonunit row can meet at most two cofactors. -/
theorem op_nest_local {F H : X} {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : rc_count Q e o F) (nf : ¬ SameRow Q F o)
    (df : CountDvd Q e o d F) (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (cover : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i m → CountDvd Q e o i F)
    (ym : IntrinsicSum Q y m z) (ml : am_mul Q e o m l z)
    (prod : OPRowProduct Q e o S H a)
    (blocks : ∀ p, S p → OPManyBlock Q e o F k v m p l)
    (read : ∀ p, S p → ∃ q, OPNestEcho Q e o d b H p q ∧ OPNestHit Q e o F k v p q) :
    ∀ j g, IntrinsicSum Q j j g → Smaller Q e o g H → OPNestAvoid Q e o d b S j := by
  intro j g jj gh B i U family ok ij
  have hi := (op_row_counts w family).1
  obtain ⟨c,ii⟩ := (an_group w).reversible.toProbeSum.total i i
  have ch := op_limit_strict w (count_add w hi hi ii) (op_row_counts w prod).1
    (op_limit_add w ij ij ii jj) gh
  let A := fun p q => OPNestEcho Q e o d b H p q ∧ OPNestHit Q e o F k v p q
  have pick : ∀ p, S p → ∃ q, A p q ∧ rc_count Q e o q := by
    intro p sp
    obtain ⟨q,rd⟩ := read p sp
    exact ⟨q,rd,rd.1.1.2.1⟩
  obtain ⟨p,q,sp,rd,free⟩ := op_nest_dodge w two prod pick
    (fun p r s _ _ _ _ sp sr ss hp hr hs => op_nest_thin w two hf nf df fk uv cover ym ml
      hp.2 hr.2 hs.2 (blocks p sp) (blocks r sr) (blocks s ss)
      hp.1.1.2.1 hr.1.1.2.1 hs.1.1.2.1) family ok ii ch
  exact ⟨p,q,sp,rd.1.1,free⟩

#print axioms op_nest_read
#print axioms op_nest_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
