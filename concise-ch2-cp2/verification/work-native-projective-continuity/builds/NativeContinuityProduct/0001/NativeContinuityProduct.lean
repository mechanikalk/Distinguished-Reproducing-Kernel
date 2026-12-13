import NativeContinuityUnique

/-! For nearby inputs, write the product difference as (u−x)y + u(v−y). Each term has its own tolerance. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (m : Mobile Q e f i)
include m

theorem local_bound (fx : Finite Q e f x) :
    ∃ a, Positive Q e a ∧ ∀ {u}, Ball Q e u x e → Bound Q e f u a := by
  obtain ⟨_,ha,bx⟩ := fx
  have rx : Radial Q e x := by obtain ⟨_,_,nx,_⟩ := bx; exact norm_input nx
  obtain ⟨_,ho⟩ := m.tests.origin
  obtain ⟨_,ab⟩ := m.panel.moves.sum_exists ho (pos_axis m ha) (b:=e) (.inl rfl)
  obtain ⟨_,dd⟩ := m.panel.moves.sum_exists ho ab.1 ab.1
  have pd := pos_add m ha (pos_unit m) ab
  refine ⟨_,pos_add m pd pd dd,?_⟩
  intro u ux
  obtain ⟨_,xd,d⟩ := (ball_iff m rx (pos_unit m)).mp ux
  exact bound_sum m bx d xd ab dd

theorem close_mul (fx : Finite Q e f x) (fy : Finite Q e f y) (ht : Positive Q e t) :
    ∃ a b, Positive Q e a ∧ Positive Q e b ∧
      ∀ {z u v w}, Times Q e f x y z → Times Q e f u v w →
        Ball Q e u x e → Ball Q e u x a → Ball Q e v y b → Ball Q e w z t := by
  obtain ⟨_,pa,est⟩ := bound_quarter m ht
  obtain ⟨_,pr,localU⟩ := local_bound m fx
  obtain ⟨_,ps,boundY⟩ := fy
  obtain ⟨_,da,sa⟩ := pos_div m ps pa
  obtain ⟨_,db,rb⟩ := pos_div m pr pa
  refine ⟨_,_,da,db,?_⟩
  intro z u v w xy uv base ux vy
  obtain ⟨hb,l,r,s⟩ := m.panel.toPanel
  obtain ⟨_,ho⟩ := m.tests.origin
  have prod := (m.panel.times_iff _ _ _).mpr xy
  obtain ⟨_,xd,d⟩ := (ball_iff m prod.1 da).mp ux
  obtain ⟨_,yk,k⟩ := (ball_iff m prod.2.1 db).mp vy
  have rd := ((m.panel.plus_iff _ _ _).mpr xd).2.1
  have rk := ((m.panel.plus_iff _ _ _).mpr yk).2.1
  obtain ⟨_,dy⟩ := l.product_exists r s rd prod.2.1
  obtain ⟨_,uy⟩ := l.product_exists r s xd.1 prod.2.1
  obtain ⟨_,uk⟩ := l.product_exists r s xd.1 rk
  have low := l.right_dist r s hb xd xy dy uy
  have up := l.left_dist r s hb yk uy uk uv
  obtain ⟨_,sum⟩ := l.sum_exists ho (product_axis dy) (product_axis uk)
  have a := bound_mul m boundY d (m.panel.drawing_comm dy) sa
  have b := bound_mul m (localU base) k uk rb
  exact ball_from m (l.regroup r s hb low sum up) (est a b sum)

theorem add_end (hx : End Q e U x) (hy : End Q e V y) (xy : Plus Q e f x y z) :
    End Q e (fun j w => ∃ u v, U j u ∧ V j v ∧ Plus Q e f u v w) z := by
  intro t ht
  obtain ⟨_,pa,g⟩ := close_add m ht
  apply tail_map (both_tails m (at_end hx pa) (at_end hy pa))
  rintro _ _ ⟨a,b⟩ _ ⟨_,_,u,v,uv⟩
  exact g xy uv (a _ u) (b _ v)

theorem mul_end (hx : End Q e U x) (hy : End Q e V y)
    (fx : Finite Q e f x) (fy : Finite Q e f y) (xy : Times Q e f x y z) :
    End Q e (fun j w => ∃ u v, U j u ∧ V j v ∧ Times Q e f u v w) z := by
  intro t ht
  obtain ⟨_,_,pa,pb,g⟩ := close_mul m fx fy ht
  apply tail_map (both_tails m (at_end hx (pos_unit m))
    (both_tails m (at_end hx pa) (at_end hy pb)))
  rintro _ _ ⟨base,a,b⟩ _ ⟨_,_,u,v,uv⟩
  exact g xy uv (base _ u) (a _ u) (b _ v)

#print axioms local_bound
#print axioms close_mul
#print axioms add_end
#print axioms mul_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
