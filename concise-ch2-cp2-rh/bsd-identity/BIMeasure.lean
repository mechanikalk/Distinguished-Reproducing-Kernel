import BIColumns
import BIGap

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


variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

theorem bi_axes (w : rw_marked Q e o f M D P) (seq : HVSequence Q e o i q C)
    (val : HVAt Q C z s c t) : Aligned Q e c ∧ Aligned Q e t := by
  obtain ⟨u,h,v,g,U,H,V,G,path,add,change⟩ := val
  suffices Aligned Q e u ∧ Aligned Q e h ∧ Aligned Q e v ∧ Aligned Q e g ∧
      Aligned Q e U ∧ Aligned Q e H ∧ Aligned Q e V ∧ Aligned Q e G by
    obtain ⟨ru,_,_,rg,rU,_,_,rG⟩ := this
    exact ⟨an_sum_axis w ru rg add,an_sum_axis w rU rG change⟩
  refine seq (fun _ T => ∀ {u h v g U H V G}, T z s u h v g U H V G →
    Aligned Q e u ∧ Aligned Q e h ∧ Aligned Q e v ∧ Aligned Q e g ∧
    Aligned Q e U ∧ Aligned Q e H ∧ Aligned Q e V ∧ Aligned Q e G) ?_ ?_ path
  · rintro _ _ _ _ _ _ _ _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨am_unit,am_null w,am_null w,am_unit,am_null w,am_null w,am_null w,am_null w⟩
  rintro _ _ _ _ _ prev _ _ _ _ _ _ _ _ _ _ _
    ⟨_,_,_,_,_,_,_,_,base,⟨a,_,hu,b⟩,d,_,gv,l⟩
  obtain ⟨ru,rh,rv,rg,rU,rH,rV,rG⟩ := prev base
  obtain ⟨rx,rj⟩ := norm_step_axes w ru rh a
  obtain ⟨ry,rk⟩ := norm_step_axes w rv rg d
  obtain ⟨rX,rJ⟩ := norm_step_axes w rU (an_sum_axis w rH ru hu) b
  exact ⟨rx,rj,ry,rk,rX,rJ,norm_step_axes w rV (an_sum_axis w rG rv gv) l⟩

theorem bi_zero_area (w : rw_marked Q e o f M D P)
    (area : Area Q e o x j y k m) (xo : SameRow Q x o) (yo : SameRow Q y o) :
    SameRow Q m o := by
  obtain ⟨_,_,xk,yj,sum⟩ := area
  exact am_trans ((rc_add_zero w ((am_zero w yj).mpr (.inl yo))).mp (an_swap w sum))
    ((am_zero w xk).mpr (.inl xo))

theorem bi_area_row (w : rw_marked Q e o f M D P)
    (area : Area Q e o x j y k m) (mr : SameRow Q m r) : Area Q e o x j y k r := by
  obtain ⟨_,_,xk,yj,sum⟩ := area
  exact ⟨_,_,xk,yj,(ag_rows w am_refl mr am_refl).mp sum⟩

/-- Both formulas determine *all* area and leading readings by rows. -/
theorem bi_measure (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (seq : HVSequence Q e o i q C) (rz : Aligned Q e z) (qn : NormAt Q e o q n)
    (nn : ¬ SameRow Q n o) (val : HVAt Q C z z c t) :
    ∃ a m b l, am_mul Q e o c c a ∧ am_mul Q e o a n m ∧
      am_mul Q e o t t b ∧ am_mul Q e o b n l ∧
      (∀ r, BIArea Q e o C z r ↔ SameRow Q r m) ∧
      ∀ r, BISecond Q e o C z r ↔ SameRow Q c o ∧ SameRow Q r l := by
  obtain ⟨rc,rt⟩ := bi_axes w seq val
  obtain ⟨a,cc,_⟩ := am_total w rc c
  obtain ⟨b,tt,_⟩ := am_total w rt t
  obtain ⟨m,an',_⟩ := am_total w (am_closed w cc rc) n
  obtain ⟨l,bn,_⟩ := am_total w (am_closed w tt rt) n
  have law := fun {x j y k A B E F} (cols : BIColumns Q e o C z x j y k A B E F) =>
    bi_areas w hi seq qn val cc an' tt bn cols
  obtain ⟨x,j,y,k,A,B,E,F,cols⟩ := bi_columns w hi seq rz
  refine ⟨a,m,b,l,cc,an',tt,bn,?_,?_⟩
  · intro r
    constructor
    · rintro ⟨_,_,_,_,_,_,_,_,other,read⟩
      exact area_unique w read (law other).1
    exact fun rm => ⟨x,j,y,k,A,B,E,F,cols,bi_area_row w (law cols).1 (am_rev rm)⟩
  intro r
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,other,xo,_,yo,_,read⟩
    have zero := bi_zero_area w (law other).1 xo yo
    have co := (ro_cases w c).resolve_right (fun nc => aq_live w an' (aq_live w cc nc nc) nn zero)
    exact ⟨co,area_unique w read ((law other).2 co).2.2.2.2⟩
  rintro ⟨co,rl⟩
  obtain ⟨xo,jo,yo,ko,read⟩ := (law cols).2 co
  exact ⟨x,j,y,k,A,B,E,F,cols,xo,jo,yo,ko,bi_area_row w read (am_rev rl)⟩

#print axioms bi_axes
#print axioms bi_zero_area
#print axioms bi_area_row
#print axioms bi_measure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
