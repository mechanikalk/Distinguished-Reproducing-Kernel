import RHReadRoots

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
variable {A B C E F G H I J S T U V W Y Z : X}

/-- The coefficient after deleting both primes is the same in either
    order. The intersection j is the coefficient of the common multiples.
    The last line is inclusion-exclusion, A + D = (B + C) + j. -/
def DeletionSquare (Q : X → X → Prop) (e o A u v B C E j : X) : Prop :=
  ∃ r t h k x y, IntrinsicSum Q B r A ∧ IntrinsicSum Q C t A ∧
    am_mul Q e o u r A ∧ am_mul Q e o v t A ∧
    IntrinsicSum Q E k B ∧ IntrinsicSum Q E h C ∧
    am_mul Q e o v k B ∧ am_mul Q e o u h C ∧
    IntrinsicSum Q h j r ∧ IntrinsicSum Q k j t ∧ am_mul Q e o v j r ∧ am_mul Q e o u j t ∧
    IntrinsicSum Q A E x ∧ IntrinsicSum Q B C y ∧ IntrinsicSum Q y j x

/-- The two routes to the doubly deleted coefficient and the intersection
    use only the field operations already recovered on the axis. -/
theorem deletion_square (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ra : Aligned Q e A) (ru : Aligned Q e u) (nu : ¬ SameRow Q u o)
    (rv : Aligned Q e v) (nv : ¬ SameRow Q v o) (uv : am_mul Q e o u v z) :
    ∃ B C E j, DeletionSquare Q e o A u v B C E j ∧ am_mul Q e o z j A ∧
      ∀ b c d i, DeletionSquare Q e o A u v b c d i → b=B ∧ c=C ∧ d=E ∧ i=j := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨B,r,rB,br,ur,one⟩ := deletion_data w pin ra ru nu
  obtain ⟨C,t,rC,ct,vt,two⟩ := deletion_data w pin ra rv nv
  obtain ⟨E,k,rE,ek,vk,three⟩ := deletion_data w pin rB rv nv
  obtain ⟨j,jv⟩ := ap_divide w rv (az_diff_axis w rB ra br) nv
  have vj := aq_comm w jv rv
  have zj := am_compose w uv vj ur
  obtain ⟨l,ul,_⟩ := am_total w ru j
  obtain ⟨_,vl,_⟩ := am_total w rv l
  have lt := (am_cancel w nv vl vt).mpr
    (am_congr w (am_compose w (aq_comm w uv rv) ul vl) zj am_refl am_refl)
  have uj := am_move w ul am_refl am_refl lt
  obtain ⟨d,kj'⟩ := total k j
  obtain ⟨_,vd,_⟩ := am_total w rv d
  have dt := (am_cancel w nv vd vt).mpr (group.single (ag_distrib w kj' vk vj vd) br)
  have kj := (ag_rows w am_refl am_refl dt).mp kj'
  obtain ⟨h,jh⟩ := group.reversible.onto j r
  have hj := an_swap w jh
  obtain ⟨s,eh'⟩ := total E h
  have sc := group.cancel (an_swap w (raq_medial w ek hj eh' kj br)) (an_swap w ct) am_refl
  have eh := (ag_rows w am_refl am_refl sc).mp eh'
  obtain ⟨_,uh',_⟩ := am_total w ru h
  have uh := am_move w uh' am_refl am_refl
    (group.cancel (ag_distrib w jh uj uh' ur) (an_swap w ct) am_refl)
  obtain ⟨x,ax⟩ := total A E
  obtain ⟨y,bc⟩ := total B C
  obtain ⟨m,er⟩ := total E r
  have cj := defect_assoc w eh hj er
  have bm := az_rotate w br (an_swap w er) ax
  have yj := defect_assoc w bc cj bm
  refine ⟨B,C,E,j,⟨r,t,h,k,x,y,br,ct,ur,vt,ek,eh,vk,uh,hj,kj,vj,uj,ax,bc,yj⟩,zj,?_⟩
  rintro b c d i ⟨R,T,_,K,_,_,bR,cT,uR,vT,dk,_,vK,_,_,_,vi,_⟩
  obtain ⟨rfl,rfl⟩ := one b R bR uR
  obtain ⟨rfl,_⟩ := two c T cT vT
  obtain ⟨rfl,_⟩ := three d K dk vK
  exact ⟨rfl,rfl,rfl,pin (rw_exact pin (ad_axis w jv)) ((am_cancel w nv vi vj).mpr am_refl)⟩

/-- Two distinct coefficient readings recover the local factor u,
    even if the coefficient B after deletion vanishes. -/
theorem recover_removed (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ra : Aligned Q e A) (na : ¬ SameRow Q A o) (rb : Aligned Q e B)
    (change : ¬ SameRow Q B A) :
    ∃ u, Aligned Q e u ∧ ¬ SameRow Q u o ∧
      ∀ b d, IntrinsicSum Q b d A → am_mul Q e o u d A → b=B := by
  obtain ⟨r,br⟩ := (an_group w).reversible.onto B A
  have rr := az_diff_axis w rb ra br
  have nr := fun h => change ((rc_add_zero w h).mp br)
  obtain ⟨u,ur⟩ := ap_divide w rr ra nr
  have nu := fun h => na ((am_zero w ur).mpr (.inl h))
  refine ⟨u,ad_axis w ur,nu,?_⟩
  intro b d bd ud
  have dr := (am_cancel w nu ud ur).mpr am_refl
  exact pin (rw_exact pin rb) ((an_group w).cancel
    (an_swap w ((ag_rows w am_refl dr am_refl).mp bd)) (an_swap w br) am_refl)

/-- The factorization of the deleted coefficient is a consequence of
    the two routes, not an extra input to the coefficient square. -/
theorem deleted_product (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e A) (rb : Aligned Q e B) (rc : Aligned Q e C)
    (nu : ¬ SameRow Q u o) (sq : DeletionSquare Q e o A u v B C E j) :
    ∃ x, am_mul Q e o A E x ∧ am_mul Q e o B C x := by
  obtain ⟨r,_,h,_,_,_,br,_,ur,_,_,eh,_,uh,_⟩ := sq
  obtain ⟨l,el⟩ := (an_group w).reversible.onto e u
  have rl := az_diff_axis w am_unit (ad_axis w ur) el
  obtain ⟨_,la,_⟩ := am_total w rl A
  obtain ⟨_,lc,_⟩ := am_total w rl C
  have ub := removed_multiple w el br ur la
  have ue := removed_multiple w el eh uh lc
  obtain ⟨x,ae,_⟩ := am_total w ra E
  obtain ⟨y,bc,_⟩ := am_total w rb C
  obtain ⟨_,ux,_⟩ := am_total w (ad_axis w ur) x
  obtain ⟨_,uy,_⟩ := am_total w (ad_axis w ur) y
  obtain ⟨k,ac,_⟩ := am_total w ra C
  obtain ⟨_,lk,_⟩ := am_total w rl k
  have left := am_assoc w la ac (am_compose w ub bc uy) lk
  obtain ⟨R,F⟩ := ap_divide w (ad_axis w ur) rc nu
  have rh := (am_cancel w nu uh (aq_comm w F (ad_axis w ur))).mpr am_refl
  have re := az_diff_axis w (ad_axis w F) rc (an_swap w ((ag_rows w am_refl rh am_refl).mp eh))
  have right := am_assoc w lc (aq_comm w ac rc)
    (am_compose w ue (aq_comm w ae re) ux) lk
  have eq := am_trans left (am_rev right)
  exact ⟨x,ae,am_move w bc am_refl am_refl ((am_cancel w nu uy ux).mpr eq)⟩

#print axioms deletion_square
#print axioms recover_removed
#print axioms deleted_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
