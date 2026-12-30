import BHqJump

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

/-- A fixed rational pair off the curve removes no hit beyond a
    finite exception. The exclusion works for every set of marks. -/
theorem bhq_point (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hx : ZRational Q e o x) (hy : ZRational Q e o y) :
    BUPoint Q e o A B x y ∨
    (¬ BUPoint Q e o A B x y ∧ BVOutside Q e o (fun p => ∀ H R,
      BVTally Q e o A B p (BVInsert Q H x y) R ↔ BVTally Q e o A B p H R)) := by
  obtain ⟨z,err,d,u,hd,nd,hu,dz⟩ := bu_clear w hA hB hx hy
  rcases hs_row_cases w z o with zo|nz
  · obtain ⟨a,b,c,r,v,cube,ax,ab,cB,yy,vz⟩ := err
    exact .inl ⟨hx,hy,a,b,c,r,v,cube,ax,ab,cB,yy,(ag_rows w am_refl zo am_refl).mp vz⟩
  have bound : ∃ b, rc_count Q e o b ∧ Box Q e o u b := by
    rcases hu with pos|⟨b,hb,bu⟩
    · exact ⟨u,pos,u,pos,bo_inside w,.inl am_refl⟩
    exact ⟨b,hb,b,hb,bo_inside w,.inr bu⟩
  obtain ⟨b,hb,box⟩ := bound
  obtain ⟨l,hl,nl,all⟩ := count_common_multiple w hb
  refine .inr ⟨fun pt => nz (bu_error_unique w err pt.2.2 am_refl am_refl),?_⟩
  refine bv_map (bv_keep hl nl) ?_
  intro p hp miss H R
  have small := (bds_bound w (.inl hp.1) hb).resolve_right (fun pb =>
    miss (all p hp.1 hp.2.1 pb))
  have same : ∀ t, BVLeft Q e o A B p (BVInsert Q H x y) t ↔
      BVLeft Q e o A B p H t := by
    intro t
    constructor
    · rintro ⟨hit,no⟩
      refine ⟨hit,?_⟩
      rintro ⟨a,c,old,cell⟩
      exact no ⟨a,c,.inl old,cell⟩
    rintro ⟨hit,no⟩
    refine ⟨hit,?_⟩
    rintro ⟨a,c,old|⟨ax,cy⟩,cell⟩
    · exact no ⟨a,c,old,cell⟩
    exact nz (bgd_lift w hA hB hp (bv_cell_move w cell ax cy am_refl)
      hit err hd nd dz box small)
  constructor
  · rintro ⟨m,a,c,pp,read,ae⟩
    exact ⟨m,a,c,pp,bv_scan read same,ae⟩
  rintro ⟨m,a,c,pp,read,ae⟩
  exact ⟨m,a,c,pp,bv_scan read (fun t => (same t).symm),ae⟩

#print axioms bhq_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
