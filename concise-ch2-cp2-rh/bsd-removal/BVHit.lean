import BVCell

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- Evaluate both coordinates first, then take their common cell.
    The cubic equality forces the tested square to be divisible by p. -/
theorem bv_hit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (pt : BUPoint Q e o A B x y) (cell : BVCell Q e o p x y t) : BUHit Q e o A B p t := by
  obtain ⟨a,b,atT,_,_,xa,yb⟩ := cell
  obtain ⟨_,_,div⟩ := id atT
  have ha : Whole Q e o a := .inl div.2.1
  have hb : Whole Q e o b := .inl div.1
  obtain ⟨z,hz,err⟩ := bu_error w hA hB ha hb
  obtain ⟨_,_,r,s,l,u,v,⟨j,xx,xj⟩,Ax,rs,lB,yy,vo⟩ := pt
  obtain ⟨c,d,i,g,k,⟨m,aa,am⟩,Aa,cd,iB,bb,kz⟩ := id err
  have jm := bv_mul w hp ha ha xa xa xx aa
  have rc := bv_mul w hp ha (whole_mul w ha ha aa) xa jm xj am
  have sd := bv_mul w hp hA ha (bv_equal w hp am_refl) xa Ax Aa
  have li := bv_add w hp rc sd rs cd
  have ug := bv_add w hp li (bv_equal w hp am_refl) lB iB
  have vk := bv_mul w hp hb hb yb yb yy bb
  obtain ⟨l',zl',nl'⟩ := bv_diff w hp vk ug vo kz
  have nz := bv_null_diff w hp nl' (bv_blank w (bv_equal w hp am_refl)) (an_swap w zl')
  obtain ⟨s',zz,_⟩ := am_total w (am_star_axis w (whole_real w hz)) z
  exact ⟨a,b,z,s',atT,err,zz,bv_square w hp nz hz am_one_left (count_one w) zz⟩

theorem bv_lift (w : rw_marked Q e o f M D P) (hx : ZRational Q e o x) :
    BVOutside Q e o (fun p => ∃ a, rc_count Q e o a ∧ Smaller Q e o a p ∧ BVAt Q e o p x a) := by
  obtain ⟨d,u,hd,nd,hu,dx⟩ := hx
  exact ⟨d,hd,nd,fun _ hp pd => bv_reduce w hp hd pd hu dx⟩

theorem bv_seen (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (pt : BUPoint Q e o A B x y) :
    BVOutside Q e o (fun p => ∀ m, am_mul Q e o p p m →
      ∃ t, BVCell Q e o p x y t ∧ BQSeen Q e o (BUHit Q e o A B p) m t) := by
  refine bv_map (bv_join w (bv_lift w pt.1) (bv_lift w pt.2.1)) ?_
  rintro p hp ⟨⟨a,ha,ap,xa⟩,b,hb,bp,yb⟩ m pp
  obtain ⟨t,ht,nt,tm,atT,_⟩ := (bq_grid w hp.1 hp.2.1 pp).2 a b ha hb ap bp
  have cell : BVCell Q e o p x y t := ⟨a,b,atT,ap,bp,xa,yb⟩
  exact ⟨t,cell,ht,nt,tm,bv_hit w hA hB hp pt cell⟩

#print axioms bv_hit
#print axioms bv_lift
#print axioms bv_seen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
