import BEOrder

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

theorem be_read (w : rw_marked Q e o f M D P) (box : BEBox Q e o k r n u)
    (ku : am_mul Q e o k u x) (nn : am_mul Q e o n n d)
    (rd : am_mul Q e o r d y) : Box Q e o x y := by
  obtain ⟨b,c,t,kb,nc,rt,h⟩ := box
  have ty := am_congr w rt rd am_refl (am_congr w nc nn am_refl am_refl)
  exact bo_box w (am_congr w kb ku am_refl am_refl)
    (be_extent w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ty⟩ h)

theorem be_more (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    (rs : Within Q e o r s) (box : BEBox Q e o k r n u) : BEBox Q e o k s n u := by
  obtain ⟨x,d,y,ku,nn,rd,b⟩ := box
  have hd := count_mul w hn hn nn
  obtain ⟨z,ds,_⟩ := am_total w (cd_axis w hd) s
  obtain ⟨i,hi,ri⟩ := rs
  have hr := ad_axis w rd
  have hs := an_sum_axis w hr (cd_axis w hi) ri
  exact ⟨x,d,z,ku,nn,aq_comm w ds hs,be_extent w
    (be_mono w hd ⟨i,hi,ri⟩ (aq_comm w rd (cd_axis w hd)) ds) b⟩

theorem be_reduce (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (np : ¬ SameRow Q p o) (hk : rc_count Q e o k) (hr : rc_count Q e o r)
    (hn : rc_count Q e o n) (hu : Whole Q e o u)
    (pk : am_mul Q e o p k j) (pr : am_mul Q e o p r s)
    (box : BEBox Q e o j s n u) : BEBox Q e o k r n u := by
  obtain ⟨d,hd,nn⟩ := cd_mul w hn hn
  obtain ⟨x,ku,_⟩ := am_total w (cd_axis w hk) u
  obtain ⟨y,hy,rd⟩ := cd_mul w hr hd
  obtain ⟨a,px,_⟩ := am_total w (cd_axis w hp) x
  obtain ⟨b,_,py'⟩ := cd_mul w hp hy
  exact ⟨x,d,y,ku,nn,rd,be_drop w hp np hy (whole_mul w (.inl hk) hu ku) px py'
    (be_read w box (am_compose w pk ku px) nn (am_compose w pr rd py'))⟩

theorem be_extend (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (pk : am_mul Q e o p k j) (pr : am_mul Q e o p r s)
    (box : BEBox Q e o k r n u) : BEBox Q e o j s n u := by
  obtain ⟨x,d,y,ku,nn,rd,b⟩ := box
  obtain ⟨a,px,_⟩ := am_total w (cd_axis w hp) x
  obtain ⟨c,py',_⟩ := am_total w (cd_axis w hp) y
  exact ⟨a,d,c,am_compose w pk ku px,nn,am_compose w pr rd py',
    bq_box_mul w (be_self w hp) b px py'⟩

theorem be_factor (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (pk : am_mul Q e o p k j)
    (pu : am_mul Q e o p u v) (box : BEBox Q e o j r n u) : BEBox Q e o k r n v := by
  obtain ⟨x,d,y,ju,nn,rd,b⟩ := box
  obtain ⟨a,kv,_⟩ := am_total w (cd_axis w hk) v
  have ja := am_compose w (aq_comm w pk (cd_axis w hk)) pu kv
  exact ⟨a,d,y,kv,nn,rd,bo_box w (am_congr w ju ja am_refl am_refl) b⟩

theorem be_times (w : rw_marked Q e o f M D P)
    (ab : Box Q e o a b) (au : am_mul Q e o a u v) (br : am_mul Q e o b r s)
    (box : BEBox Q e o k r n u) : BEBox Q e o k s n v := by
  obtain ⟨x,d,y,ku,nn,rd,h⟩ := box
  obtain ⟨t,ax,_⟩ := am_total w (ad_axis w au) x
  obtain ⟨c,by',_⟩ := am_total w (ad_axis w br) y
  exact ⟨t,d,c,packet_commute w au ku ax,nn,am_compose w br rd by',bq_box_mul w ab h ax by'⟩

theorem be_add (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r) (hs : rc_count Q e o s)
    (l : BEBox Q e o k r n u) (h : BEBox Q e o k s n v) (uv : IntrinsicSum Q u v z)
    (rs : IntrinsicSum Q r s t) : BEBox Q e o k t n z := by
  obtain ⟨x,d,y,ku,nn,rd,b⟩ := l
  obtain ⟨a,kv,_⟩ := am_total w (cd_axis w hk) v
  obtain ⟨c,sd,_⟩ := am_total w (cd_axis w hs) d
  obtain ⟨i,kz,_⟩ := am_total w (cd_axis w hk) z
  obtain ⟨j,td,_⟩ := am_total w (cd_axis w (count_add w hr hs rs)) d
  exact ⟨i,d,j,kz,nn,td,be_plus w b (be_read w h kv nn sd)
    (ag_distrib w uv ku kv kz) (ad_right w (an_group w) rs rd sd td)⟩

theorem be_diff (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k)
    (hr : rc_count Q e o r) (hs : rc_count Q e o s)
    (l : BEBox Q e o k r n u) (h : BEBox Q e o k s n v) (zv : IntrinsicSum Q z v u)
    (rs : IntrinsicSum Q r s t) : BEBox Q e o k t n z := by
  obtain ⟨x,d,y,ku,nn,rd,b⟩ := l
  obtain ⟨a,kv,_⟩ := am_total w (cd_axis w hk) v
  obtain ⟨c,sd,_⟩ := am_total w (cd_axis w hs) d
  obtain ⟨i,kz,_⟩ := am_total w (cd_axis w hk) z
  obtain ⟨j,td,_⟩ := am_total w (cd_axis w (count_add w hr hs rs)) d
  exact ⟨i,d,j,kz,nn,td,bq_box_diff w b (be_read w h kv nn sd)
    (ag_distrib w zv kz kv ku) (ad_right w (an_group w) rs rd sd td)⟩

#print axioms be_read
#print axioms be_more
#print axioms be_reduce
#print axioms be_extend
#print axioms be_factor
#print axioms be_times
#print axioms be_add
#print axioms be_diff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
