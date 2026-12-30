import BCvIndex
import BCvNull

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


theorem bcv_pair_move (w : rw_marked Q e o f M D P)
    (pair : BCvPair Q e o A p x y) (xu : SameRow Q x u) (yv : SameRow Q y v) :
    BCvPair Q e o A p u v := by
  obtain ⟨a,b,c,d,g,h,xx,xy,yy,ab,dc,ga,nh⟩ := pair
  exact ⟨a,b,c,d,g,h,am_move w xx xu xu am_refl,am_move w xy xu yv am_refl,
    am_move w yy yv yv am_refl,ab,dc,ga,nh⟩

/-- Compute the collision factor once at the cell supplied by
    division. Every witness at the same index has the same residue. -/
theorem bcv_read (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hm : rc_count Q e o m) :
    ∃ d l, CountRead Q e o (BCvHit Q e o A p) m d l := by
  refine count_read_exists w ?_ hm
  intro i hi
  rcases rc_cases hi with io|⟨l,hl,li⟩
  · refine .inr ?_
    rintro ⟨_,_,⟨_,ai,div⟩,_⟩
    exact roc_live w (residue_count w hp.1 div) ai io
  obtain ⟨y,x,div⟩ := residue_exists w hl hp.1 hp.2.1
  have cell : BQCell Q e o p i x y := ⟨l,li,div⟩
  obtain ⟨a,ha,xx⟩ := cd_mul w div.2.1 div.2.1
  obtain ⟨b,hb,xy⟩ := cd_mul w div.2.1 div.1
  obtain ⟨c,hc,yy⟩ := cd_mul w div.1 div.1
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨d,ab⟩ := plus a b
  obtain ⟨g,dc⟩ := plus d c
  obtain ⟨h,ga⟩ := plus g A
  have hg := count_add w (count_add w ha hb ab) hc dc
  rcases bcv_decide w hp (whole_add w (.inl hg) hA ga) with hit|miss
  · exact .inl ⟨x,y,cell,a,b,c,d,g,h,xx,xy,yy,ab,dc,ga,hit⟩
  refine .inr ?_
  rintro ⟨u,v,other,pair⟩
  obtain ⟨ux,vy⟩ := bq_cell_unique w hp.1 other cell am_refl
  obtain ⟨j,k,r,s,t,z,xj,xk,yr,jk,sr,ta,q,w',n,hq,pq,hw,qz,pw⟩ := bcv_pair_move w pair ux vy
  have sd := grp.single ((ag_rows w (am_congr w xj xx am_refl am_refl)
    (am_congr w xk xy am_refl am_refl) am_refl).mp jk) ab
  have tg := grp.single ((ag_rows w sd (am_congr w yr yy am_refl am_refl) am_refl).mp sr) dc
  have zh := grp.single ((ag_rows w tg am_refl am_refl).mp ta) ga
  exact miss ⟨q,w',n,hq,pq,hw,am_move w qz am_refl zh am_refl,pw⟩

/-- The cubic label and the conic constraint refer to the same
    abscissa, even when their two cell witnesses were chosen apart. -/
theorem bcv_table (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ht : rc_count Q e o t) (tp : Smaller Q e o t p)
    (test : ∀ i, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i m →
      (C i ↔ BCvHit Q e o A p i ∧ BCvOn Q e o p (BCvValue Q e o A B p) i t)) :
    BCvTable Q e o p m C (fun x y => BCvValue Q e o A B p x t ∧ BCvPair Q e o A p x y) := by
  intro i x y hi ni im cell
  have eq := test i hi ni im
  constructor
  · intro yes
    obtain ⟨⟨u,v,uv,pair⟩,_,_,a,b,ab,at'⟩ := eq.mp yes
    obtain ⟨ux,vy⟩ := bq_cell_unique w hp.1 uv cell am_refl
    exact ⟨bcv_value_move w at' (bq_cell_unique w hp.1 ab cell am_refl).1 am_refl,
      bcv_pair_move w pair ux vy⟩
  rintro ⟨xt,pair⟩
  exact eq.mpr ⟨⟨x,y,cell,pair⟩,ht,tp,x,y,cell,xt⟩

#print axioms bcv_pair_move
#print axioms bcv_read
#print axioms bcv_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
