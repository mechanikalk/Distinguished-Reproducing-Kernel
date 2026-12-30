import BYyOmit
import BYyChange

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

theorem byy_copies (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (hp : CountPrime Q e o p)
    (keep : ¬ CountDvd Q e o p h) (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (ph : am_mul Q e o p h g) (right : BORepeat Q e o (BUCoeff Q e o A B g) k H)
    (hq : rc_count Q e o q)
    (law : ∀ n, rc_count Q e o n → ¬ SameRow Q n o →
      (∃ u, BMvRead Q e o A B p k F G n u) ∧
      ∀ u v y δ, BMvRead Q e o A B p k F G n u → BOTotal Q e o H n v →
        BKAt Q e o G n p y → am_mul Q e o q y δ → IntrinsicSum Q v δ u) :
    BYyCopies Q e o A B p k F G H q := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨_,_,_,_,out,_⟩ := bmv_filter w hA hB mask path hp keep ph right
  intro n δ hn nn
  obtain ⟨⟨a,ra⟩,test⟩ := law n hn nn
  constructor
  · rintro ⟨u,v,read,total,delta⟩
    obtain ⟨y,atp⟩ := (bk_at_data w data hn).1 p hp.1 hp.2.1
    obtain ⟨d,qy,_⟩ := am_total w (cd_axis w hq) y
    have vd := test u v y d read total atp qy
    exact ⟨y,atp,am_move w qy am_refl am_refl ((an_group w).cancel vd delta am_refl)⟩
  rintro ⟨y,atp,qy⟩
  obtain ⟨v,total⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
  exact ⟨a,v,ra,total,test a v y δ ra total atp qy⟩

theorem byy_move (eq : ∀ x y, F x y ↔ I x y)
    (read : BMvRead Q e o A B p k F G n u) : BMvRead Q e o A B p k I G n u := by
  obtain ⟨c,r,d,a,x,y,z,⟨m,pp,scan⟩,rest⟩ := read
  refine ⟨c,r,d,a,x,y,z,⟨m,pp,bv_scan scan ?_⟩,rest⟩
  intro t
  constructor
  · rintro ⟨hit,miss⟩
    refine ⟨hit,?_⟩
    rintro ⟨i,j,ij,cell⟩
    exact miss ⟨i,j,(eq i j).mpr ij,cell⟩
  rintro ⟨hit,miss⟩
  refine ⟨hit,?_⟩
  rintro ⟨i,j,ij,cell⟩
  exact miss ⟨i,j,(eq i j).mp ij,cell⟩

theorem byy_congr (eq : ∀ x y, F x y ↔ I x y) (copies : BYyCopies Q e o A B p k F G H q) :
    BYyCopies Q e o A B p k I G H q := by
  intro n δ hn nn
  constructor
  · rintro ⟨u,v,read,total,add⟩
    exact (copies n δ hn nn).mp ⟨u,v,byy_move (fun x y => (eq x y).symm) read,total,add⟩
  intro pair
  obtain ⟨u,v,read,total,add⟩ := (copies n δ hn nn).mpr pair
  exact ⟨u,v,byy_move eq read,total,add⟩

theorem byy_list (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hq : rc_count Q e o q) (list : BCuList Q e o A B s F) (sum : IntrinsicSum Q s q k) :
    BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
      ∀ G g H, BORepeat Q e o (BUCoeff Q e o A B h) k G → am_mul Q e o p h g →
        BORepeat Q e o (BUCoeff Q e o A B g) k H → BYyCopies Q e o A B p k F G H q) := by
  refine bv_map (byy_omit w hA hB mask nh list sum) ?_
  rintro p hp ⟨keep,law⟩
  exact ⟨keep,fun G g H path ph right =>
    byy_copies w hA hB mask hp keep path ph right hq (law G g H path ph right)⟩

#print axioms byy_copies
#print axioms byy_move
#print axioms byy_congr
#print axioms byy_list
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
