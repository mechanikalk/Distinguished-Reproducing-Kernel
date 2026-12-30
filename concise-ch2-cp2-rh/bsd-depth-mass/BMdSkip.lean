import BMdBase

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

/-- An omitted successor introduces no new term. Moving from p to
    j=p-1 only relaxes the same comparison. -/
theorem bmd_skip (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hl : rc_count Q e o l)
    (jp : IntrinsicSum Q j e p) (next : BMdAt Q e o G p l t x) :
    BMdAt Q e o G j l t x := by
  intro m r u v a xx hr all src dst jl
  obtain ⟨b,pl⟩ := (an_group w).reversible.toProbeSum.total p l
  obtain ⟨s,z,pu,bv,sz⟩ := next m r u v b xx hr all src dst pl
  have hp := rc_succ hj jp
  have hu := (biv_seen w src (fun _ _ _ _ _ => bnp_count w)).1
  have hv := (biv_seen w dst (fun _ _ _ _ _ => bnp_count w)).1
  obtain ⟨c,hc,ju⟩ := cd_mul w hj hu
  obtain ⟨d,hd,av⟩ := cd_mul w (count_add w hj hl jl) hv
  obtain ⟨q,_,pc⟩ := cd_mul w hp hc
  obtain ⟨n,_,pd⟩ := cd_mul w hp hd
  obtain ⟨k,_,jz⟩ := cd_mul w hj (count_mul w (count_add w hp hl pl) hv bv)
  obtain ⟨g,_,pj⟩ := cd_mul w hp hj
  obtain ⟨i,_,il⟩ := cd_mul w hj hl
  obtain ⟨s',_,sl⟩ := cd_mul w hp hl
  obtain ⟨u',_,jb⟩ := cd_mul w hj (count_add w hp hl pl)
  obtain ⟨v',_,pa⟩ := cd_mul w hp (count_add w hj hl jl)
  have gp := ag_distrib w pl (aq_comm w pj (cd_axis w hj)) il jb
  have gs := ag_distrib w jl pj sl pa
  have is' : Within Q e o i s' := ⟨l,hl,ad_right w (an_group w) jp il am_one_left sl⟩
  have uv := bds_harmonic_add w (bo_inside w) is' gp gs
  have qk := be_mono w hj sz (packet_commute w pu ju pc) jz
  have kn := be_mono w hv uv (aq_comm w (am_compose w jb bv jz) (cd_axis w hv))
    (aq_comm w (am_compose w pa av pd) (cd_axis w hv))
  exact ⟨c,d,ju,av,be_order w hp (roc_live w hj jp) hc hd pc pd (within_trans w qk kn)⟩

/-- If p is the next count, every prime at most p already lay below
    the old bound, or is p itself. -/
theorem bmd_next (w : rw_marked Q e o f M D P)
    (jp : IntrinsicSum Q j e p)
    (cover : ∀ a, CountPrime Q e o a → Within Q e o a j → CountDvd Q e o a t)
    (last : CountPrime Q e o p → CountDvd Q e o p t) :
    ∀ a, CountPrime Q e o a → Within Q e o a p → CountDvd Q e o a t := by
  rintro a ha ⟨v,hv,av⟩
  rcases rc_cases hv with vo|⟨b,hb,bv⟩
  · have ap := (rc_add_zero w vo).mp av
    have hp : CountPrime Q e o p :=
      ⟨count_move w ha.1 ap,fun po => ha.2.1 (am_trans ap po),
        fun pe => ha.2.2.1 (am_trans ap pe),fun x y hx hy xy =>
          ha.2.2.2 x y hx hy (am_move w xy am_refl am_refl (am_rev ap))⟩
    exact cd_move w (last hp) (am_rev ap) am_refl
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  have cj := rc_injective w ((rc_add_step w bv ab).mp av) jp am_refl
  exact cover a ha ⟨b,hb,(ag_rows w am_refl am_refl cj).mp ab⟩

#print axioms bmd_skip
#print axioms bmd_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
