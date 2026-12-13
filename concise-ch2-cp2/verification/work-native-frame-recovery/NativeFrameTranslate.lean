import NativeFrameTranslateProbe

/-! Transport the intrinsic sum across an incidence correspondence.
Both directions use the coverage of the two carriers. Neither direction
requires a function choosing a representative or a preimage. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (AddPoint)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {e f i x y z : X} {a b c u v w : Y}

namespace Bridge
variable (d : Bridge Q R G)
include d

private theorem send_sum (gx : G x u) (gy : G y v) (gz : G z w) (s : IntrinsicSum Q x y z) :
    IntrinsicSum R u v w := by
  obtain ⟨T,t,az⟩ := s
  let V := fun p q r => ∃ l m n, G l p ∧ G m q ∧ G n r ∧ T l m n
  refine ⟨V,⟨?_,?_,?_⟩,x,y,z,gx,gy,gz,az⟩
  · intro p q
    obtain ⟨l,gl⟩ := d.right p
    obtain ⟨m,gm⟩ := d.right q
    obtain ⟨n,h⟩ := t.total l m
    obtain ⟨r,gn⟩ := d.left n
    exact ⟨r,l,m,n,gl,gm,gn,h⟩
  · intro o ho p
    obtain ⟨j,gj⟩ := d.right o
    obtain ⟨l,gl⟩ := d.right p
    obtain ⟨left,right⟩ := t.zero ((d.origin gj).mpr ho) l
    exact ⟨⟨j,l,l,gj,gl,gl,left⟩,⟨l,j,l,gl,gj,gl,right⟩⟩
  · intro k _ _ _ _ _ _ nk first second h g
    obtain ⟨j,gj⟩ := d.right k
    obtain ⟨_,_,_,gl,gm,gn,hl⟩ := h
    obtain ⟨_,_,_,gp,gq,gr,hp⟩ := g
    exact d.same gj gn gr (t.compatible (fun oj => nk ((d.origin gj).mp oj))
      (d.flip.same gj gl gp first) (d.flip.same gj gm gq second) hl hp)

theorem intrinsic (gx : G x u) (gy : G y v) (gz : G z w) :
    IntrinsicSum Q x y z ↔ IntrinsicSum R u v w :=
  ⟨d.send_sum gx gy gz,d.flip.send_sum gx gy gz⟩

theorem point_sum (h : Three Q e f i) (k : Three R a b c) (gx : G x u) (gy : G y v)
    (gz : G z w) : AddPoint Q e f x y z ↔ AddPoint R a b u v w :=
  (intrinsic_sum h _ _ _).trans ((d.intrinsic gx gy gz).trans (intrinsic_sum k _ _ _).symm)

end Bridge

theorem relabel_sum (h : Three Q e f i) (k : Three R a b c) (p : Relabel Q R) (x y z : X) :
    AddPoint Q e f x y z ↔ AddPoint R a b (p.send x) (p.send y) (p.send z) := by
  have d : Bridge Q R (fun l u => p.send l=u) :=
    ⟨fun l => ⟨_,rfl⟩,p.onto,fun eq₁ eq₂ => eq₁ ▸ eq₂ ▸ p.respects _ _⟩
  exact d.point_sum h k rfl rfl rfl

theorem relabel_add (h : Three Q e f i) (p : Relabel Q Q) (x y z : X) :
    AddPoint Q e f x y z ↔ AddPoint Q e f (p.send x) (p.send y) (p.send z) :=
  relabel_sum h h p x y z

#print axioms Bridge.intrinsic
#print axioms Bridge.point_sum
#print axioms relabel_sum
#print axioms relabel_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile
