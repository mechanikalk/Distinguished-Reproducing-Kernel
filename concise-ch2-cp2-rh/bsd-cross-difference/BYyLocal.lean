import BYyHit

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- At the prime itself the first stride has value one. Consequently
    every list gives its surviving count translated by the same row.
    The two outputs differ by k exactly when the two counts do. -/
theorem byy_local (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (unit : G e e) (hp : CountPrime Q e o p)
    (hk : rc_count Q e o k) (base : BARead Q e o A B p (fun _ _ => False) a b)
    (obs : BARead Q e o A B p F c d) :
    BYyHit Q e o A B p k F G ↔ IntrinsicSum Q c k a := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have op : Smaller Q e o o p := ⟨p,hp.1,hp.2.1,(zero p).1⟩
  have one : ∀ y, BKAt Q e o G p p y → SameRow Q y e :=
    fun _ sy => grp.single (bk_single w data unit hp.1 hp.2.1
      (rc_null am_refl) op (zero p).2 sy) (zero e).1
  have stride := bk_stride w data hp.1 hp.2.1
  have twice := bk_stride w stride hp.1 hp.2.1
  have first := bo_sum_data w (bo_sum_data w data)
  have last := bo_sum_data w (bo_sum_data w twice)
  obtain ⟨x,tx⟩ := first.1 p hp.1 hp.2.1
  obtain ⟨z,tz⟩ := last.1 p hp.1 hp.2.1
  obtain ⟨l,pz,_⟩ := am_total w (cd_axis w hp.1) z
  obtain ⟨s,xl⟩ := plus x l
  obtain ⟨h,ph⟩ := grp.reversible.onto p s
  obtain ⟨t,ht⟩ := plus h k
  have affine : ∀ S i j u, BARead Q e o A B p S i j →
      (BMvRead Q e o A B p k S G p u ↔ IntrinsicSum Q t i u) := by
    intro S i j u read
    constructor
    · rintro ⟨i',_,r,g,x',y',z',also,ik,rg,tx',sy',tz',_,_,_,pz',gy,xl',uv⟩
      have xx := first.2.2 p p x x' hp.1 hp.2.1 am_refl tx tx'
      have zz := last.2.2 p p z z' hp.1 hp.2.1 am_refl tz tz'
      have ll := am_congr w pz pz' am_refl zz
      have ss := grp.single ((ag_rows w xx ll am_refl).mp xl) xl'
      have vg := am_congr w gy (am_one_right w (ad_axis w gy)) am_refl (one y' sy')
      have ug := (ag_rows w am_refl vg (am_rev ss)).mp uv
      obtain ⟨v,hr⟩ := plus h r
      have vu := grp.cancel (an_swap w (defect_assoc w hr rg (an_swap w ph)))
        (an_swap w ug) am_refl
      have ki := an_swap w ((ag_rows w (ba_single w also read).1 am_refl am_refl).mp ik)
      exact defect_assoc w ht ki ((ag_rows w am_refl am_refl vu).mp hr)
    intro ti
    obtain ⟨r,ik⟩ := plus i k
    obtain ⟨g,rg⟩ := grp.reversible.onto r p
    have hi : rc_count Q e o i := by
      obtain ⟨_,_,scan⟩ := read
      exact (count_read_counts w scan).2.1
    have axis := az_diff_axis w (cd_axis w (count_add w hi hk ik)) (cd_axis w hp.1) rg
    obtain ⟨y,sy⟩ := (bk_at_data w data hp.1).1 p hp.1 hp.2.1
    have gy := am_move w (am_one_right w axis) am_refl (am_rev (one y sy)) am_refl
    have hr := az_rotate w ht (an_swap w ik) ti
    exact ⟨i,j,r,g,x,y,z,read,ik,rg,tx,sy,tz,l,g,s,pz,gy,xl,
      defect_assoc w hr rg (an_swap w ph)⟩
  constructor
  · rintro ⟨u,v,orig,marked,vk⟩
    have ta := (affine _ a b u base).mp orig
    have tc := (affine F c d v obs).mp marked
    obtain ⟨r,ck⟩ := plus c k
    exact (ag_rows w am_refl am_refl (grp.cancel (az_rotate w tc ck vk) ta am_refl)).mp ck
  intro ck
  obtain ⟨u,ta⟩ := plus t a
  obtain ⟨v,tc⟩ := plus t c
  exact ⟨u,v,(affine _ a b u base).mpr ta,(affine F c d v obs).mpr tc,
    defect_assoc w tc ck ta⟩

#print axioms byy_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
