import RHTriangleTest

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

theorem positive_chart (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o) (x : X) :
    ∃ d, hs_form Q e o true (a,x) (a,x) d ∧ ro_positive Q e o d := by
  obtain ⟨d,h⟩ := hs_total w true ra ra x x
  refine ⟨d,h,?_⟩
  obtain ⟨_,_,_,_,ai,aa,xx,st,sum⟩ := h
  have pa : ro_positive Q e o _ :=
    ⟨rr_norm w ai aa,aq_live w aa na (fun z => na ((aq_star_zero w ai).mp z))⟩
  exact ro_rise w (ro_diag w xx) pa (an_swap w ((ag_rows w am_refl (am_rev st) am_refl).mp sum))

theorem mirror_triangle (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (na : ¬ SameRow Q a o) (mir : hs_mirror Q e o f (a,x) (i,y))
    (read : hs_read Q e o true a x i y q t) :
    TriangleReturn Q e o (e,o) (a,x) (i,y) ↔ q = o := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have base : hp_coords Q e o f (e,o,o) o :=
    ⟨⟨am_unit,am_null w,am_null w⟩,o,am_zero_left,(zero o).1⟩
  have root : hs_mirror Q e o f (e,o) (e,o) :=
    ⟨o,o,o,o,base,base,am_star_one,am_star_zero,am_star_zero⟩
  have cmp := mir
  obtain ⟨b,c,_,_,ax,iy,ai,_,_⟩ := cmp
  have ni := fun z => na ((aq_star_zero w ai).mp z)
  have ra := am_star_axis w ai
  have ri := am_star_axis w (am_star_rev w ai)
  have pa := positive_chart w am_unit (am_one_live w) o
  have pb := positive_chart w ra na x
  have pc := positive_chart w ri ni y
  constructor
  · rintro ⟨s,ab,tri⟩
    obtain ⟨r,sr⟩ := (an_group w).reversible.onto s e
    have first := (gram_read (A₁:=(e,o)) (A₂:=(a,x)) w).mpr ⟨ab,an_swap w sr⟩
    have second := (hs_reversed_read w (hs_mirror_law w true) root mir).mp first
    have ca := ((gram_read (A₁:=(i,y)) (A₂:=(e,o)) w).mp (hs_read_swap w second)).1
    exact (gram_unit (A₁:=(a,x)) (A₂:=(i,y)) w pin read).mp (triangle_force w pin pa pb pc ab ca tri)
  intro qo
  have live : ¬ hs_form Q e o true (e,o) (a,x) o := by
    intro h
    have ba := (hs_basis_read w true ax (j:=b) (k:=c) am_refl am_refl).1
    exact na (hs_unique w ba (hs_swap w h am_star_zero))
  obtain ⟨⟨p,hp⟩,⟨r,hr⟩⟩ := fan_spokes w pa pb live
  obtain ⟨s,pr,_⟩ := am_total w (cycle_edge_live w hp).1 r
  obtain ⟨ab,ns⟩ := (cycle_pair w pin).mp ⟨p,r,hp,hr,pr⟩
  obtain ⟨l,nl,mul⟩ := (polar_row_iff w ra ri).mp ((exact_column_iff w pin read).mp qo)
  exact ⟨s,ab,triangle_insert w pin ab ns nl mul⟩

/-- The two closed readings use the same representative and the
    recovered mirror. Neither a vanishing quadrance nor a phase is input. -/
def MirrorInsertion (Q : X → X → Prop) (e o f a b c : X) :=
  ∃ i j k x y, hp_conjugate Q e o (a,b,c) (i,j,k) ∧
    hp_coords Q e o f (a,b,c) x ∧ hp_coords Q e o f (i,j,k) y ∧
    TriangleReturn Q e o (e,o) (a,x) (i,y)

theorem insertion_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (na : ¬ SameRow Q a o) (h : MirrorReading Q e o f a b c q) :
    MirrorInsertion Q e o f a b c ↔ q = o := by
  constructor
  · rintro ⟨i,j,k,x,y,star,ax,iy,tri⟩
    have ni := fun z => na ((aq_star_zero w star.1).mp z)
    obtain ⟨r,t,read⟩ := (hs_domain w (sign:=true) (x:=x) (y:=y) ax.1.1 iy.1.1).mpr
      ⟨fun z => na ((hs_anisotropic w).mp z).1,fun z => ni ((hs_anisotropic w).mp z).1⟩
    have mir : hs_mirror Q e o f (a,x) (i,y) := ⟨b,c,j,k,ax,iy,star⟩
    have id : hp_smul Q e o e (a,b,c) (a,b,c) := ⟨am_one_left,am_one_left,am_one_left⟩
    exact (mirror_value w pin (am_one_live w) id h ⟨i,j,k,x,y,t,star,ax,iy,read⟩).trans
      ((mirror_triangle w pin na mir read).mp tri)
  intro z
  obtain ⟨i,j,k,x,y,t,star,ax,iy,read⟩ := h
  have mir : hs_mirror Q e o f (a,x) (i,y) := ⟨b,c,j,k,ax,iy,star⟩
  exact ⟨i,j,k,x,y,star,ax,iy,(mirror_triangle w pin na mir read).mpr z⟩

#print axioms positive_chart
#print axioms mirror_triangle
#print axioms MirrorInsertion
#print axioms insertion_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
