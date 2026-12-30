import BDvBack
import BCdForced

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

/-- Keep precisely the indices coprime to t in each actual layer,
    before taking the last divisor pass. Both remaining distances
    to success are obtained from the single supplied observation. -/
theorem bdv_mixed (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (left : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (right : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (ij : Within Q e o i j) (jk : Smaller Q e o j k)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) k)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∀ m c l, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o c → rc_count Q e o l →
      ∃ n b, rc_count Q e o n ∧ Smaller Q e o c n ∧ IntrinsicSum Q n l b ∧
      ∀ r, rc_count Q e o r → Within Q e o n r → Within Q e o r b →
        ∃ x y a v u z d g s,
          BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) r x ∧
          BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t H))) r y ∧
          BCdRest Q e o t G r a ∧ BCdRest Q e o t H r v ∧
          IntrinsicSum Q x a u ∧ IntrinsicSum Q y v z ∧ IntrinsicSum Q u d z ∧
          am_mul Q e o m d g ∧ am_mul Q e o r r s ∧ Box Q e o g s := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src left).2
  have out := (bo_layer w src right).2
  have row := bsp_rough_data w data ht nt
  have endRow := bsp_rough_data w out ht nt
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨a,ha,ia⟩ := ij
  obtain ⟨p,hp,np,jp⟩ := jk
  obtain ⟨d,hd,dp⟩ := (rc_cases hp).resolve_left np
  obtain ⟨q,pa⟩ := plus p a
  obtain ⟨u,da⟩ := plus d a
  have iq := az_rotate w ia (an_swap w pa) jp
  have eu := az_rotate w (an_swap w dp) da pa
  have first := bsp_layer w hA hB mask left
    ((bsp_split w src left (count_add w hp ha pa) iq).mp fade) ht nt
  have last := bsp_layer w hA hB mask right ((bsp_split w src right hp jp).mp fade) ht nt
  have oe := (grp.reversible.toProbeSum.zero (ra_origin w) e).1
  have one := (bsp_split w row (bo_more (bo_begin am_refl) oe) (count_add w hd ha da) eu).mp first
  have two := (bsp_split w endRow (bo_more (bo_begin am_refl) oe) hd (an_swap w dp)).mp last
  obtain ⟨R,mid,sub⟩ := bge_sub w (bo_repeat_data w endRow) (bo_repeat_data w row)
  have add : BGeAdd Q e o (BODiv Q e o (BSpRough Q e o t G)) R
      (BODiv Q e o (BSpRough Q e o t H)) :=
    fun n x y z hn nn nx ny nz => an_swap w (sub n y x z hn nn ny nx nz)
  obtain ⟨small,recur⟩ := bdv_back w (bo_repeat_data w row) mid (bo_repeat_data w endRow)
    add ⟨a,ha,da⟩ one two
  intro m c l hm nm hc hl
  obtain ⟨n,b,hn,cn,nb,run⟩ := bcr_run w mid small recur m c l hm nm hc hl
  refine ⟨n,b,hn,cn,nb,?_⟩
  intro r hr nr rb
  obtain ⟨a',old⟩ := bcd_rest w data ht nt hr
  obtain ⟨v,new⟩ := bcd_rest w out ht nt hr
  obtain ⟨u',x,start,column,xa⟩ := bcd_parts w data ht nt hr old
  obtain ⟨z,y,stop,next,yv⟩ := bcd_parts w out ht nt hr new
  obtain ⟨d',read⟩ := bo_exists w (bo_sum_data w mid) (rc_null am_refl) hr
  obtain ⟨g,md,_⟩ := am_total w (cd_axis w hm) d'
  obtain ⟨s,_,sq⟩ := cd_mul w hr hr
  exact ⟨x,y,a',v,u',z,d',g,s,column,next,old,new,xa,yv,
    bpg_total_add w (bo_repeat_data w row) mid (bo_repeat_data w endRow)
      add r u' d' z hr start read stop,md,sq,run r d' g s hr nr rb read md sq⟩

#print axioms bdv_mixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
