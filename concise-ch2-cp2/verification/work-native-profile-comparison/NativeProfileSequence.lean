import NativeProfileCodes

/-! A one-way inclusion of the tables transfers tolerances without
choosing a function on either axis. For streams already linked at
each sample, completeness and separation recover the reverse
implication for rapid limits. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Conjugate)
open PencilMoves (product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y : X} {a b c p q : Y} {u : Nat → X} {v : Nat → Y}

namespace Covers
variable (d : Covers Q e f i R a b c) (h : Three Q e f i) (k : Three R a b c)
include d h k

theorem norm_image (g : NormGraph Q e f x y) :
    ∃ p q, Link Q e f i R a b c x p ∧ Link Q e f i R a b c y q ∧ NormGraph R a b p q := by
  obtain ⟨_,cx,m⟩ := g
  obtain ⟨_,lx⟩ := d.total h _ cx.1
  obtain ⟨_,ly⟩ := d.total h _ (product_axis m)
  obtain ⟨_,moves,mirror,_,_⟩ := k.ground
  obtain ⟨_,cp⟩ := moves.conjugate_exists mirror lx.2.1
  exact ⟨_,_,lx,ly,_,cp,(d.scalar h k).times h k (lx.star h k cx cp) lx ly m⟩

theorem within {z : GaussianCode}
    (lx : Link Q e f i R a b c x p) (ly : Link Q e f i R a b c y q)
    (g : PointWithin Q e f i x y z) : PointWithin R a b c p q z := by
  obtain ⟨_,_,_,_,_,diff,na,nb,add,enc⟩ := g
  obtain ⟨_,_,ld,la,ma⟩ := d.norm_image h k na
  obtain ⟨_,_,_,lb,mb⟩ := d.norm_image h k nb
  obtain ⟨_,ls⟩ := d.total h _ add.1
  have scalar := d.scalar h k
  exact ⟨_,_,_,_,_,scalar.plus h k ly ld lx diff,ma,mb,scalar.plus h k la lb ls add,
    (d.encoded h k ls z).mp enc⟩

theorem rapid (m : ∀ n, Link Q e f i R a b c (u n) (v n)) :
    PointRapid Q e f i u ↔ PointRapid R a b c v := by
  constructor
  · rintro ⟨z,enc,close⟩
    exact ⟨z,fun n => (d.encoded h k (m n) (z n)).mp (enc n),
      fun n r s hr hs => (d.near h k (z r) (z s) n).mp
        (close n r s ((d.nat_le h k n r).mpr hr) ((d.nat_le h k n s).mpr hs))⟩
  · rintro ⟨z,enc,close⟩
    exact ⟨z,fun n => (d.encoded h k (m n) (z n)).mpr (enc n),
      fun n r s hr hs => (d.near h k (z r) (z s) n).mpr
        (close n r s ((d.nat_le h k n r).mp hr) ((d.nat_le h k n s).mp hs))⟩

theorem tends (m : ∀ n, Link Q e f i R a b c (u n) (v n))
    (l : Link Q e f i R a b c x p) (small : PointTends Q e f i u x) :
    PointTends R a b c v p := by
  intro z pos
  obtain ⟨N,tail⟩ := small z ((d.positive h k z).mpr pos)
  refine ⟨N,fun n hn => ?_⟩
  rcases tail n ((d.nat_le h k N n).mpr hn) with eq|close
  · exact .inl ((m n).unique k (eq.symm ▸ l))
  · exact .inr (d.within h k (m n) l close)

theorem limits (m : ∀ n, Link Q e f i R a b c (u n) (v n))
    (hu : PointRapidTo Q e f i u x) (hv : PointRapidTo R a b c v p) :
    Link Q e f i R a b c x p := by
  obtain ⟨_,moves,mirror,_,test⟩ := h.ground
  obtain ⟨_,ho⟩ := mirror.origin
  have rx := (test.separate moves ho (zero_rapid h ho) hu hu.2 (fun n => (m n).1)).1
  obtain ⟨_,l⟩ := d.total h _ rx
  obtain ⟨_,moves',mirror',_,test'⟩ := k.ground
  obtain ⟨_,ho'⟩ := mirror'.origin
  have eq := (test'.separate moves' ho' (zero_rapid k ho') hv
    (d.tends h k m l hu.2) (fun n => (m n).2.1)).2
  exact eq.symm ▸ l

theorem arrival (m : ∀ n, Link Q e f i R a b c (u n) (v n))
    (l : Link Q e f i R a b c x p) :
    PointRapidTo Q e f i u x ↔ PointRapidTo R a b c v p := by
  constructor
  · exact fun hu => ⟨(d.rapid h k m).mp hu.1,d.tends h k m l hu.2⟩
  · intro hv
    have fast := (d.rapid h k m).mpr hv.1
    obtain ⟨_,small⟩ := h.point.limits.finish fast
    have linked := d.limits h k m ⟨fast,small⟩ hv
    exact ⟨fast,linked.flip.unique h l.flip ▸ small⟩

#print axioms norm_image
#print axioms within
#print axioms rapid
#print axioms tends
#print axioms limits
#print axioms arrival
end Covers
end Concise.NativeIncidenceDiagram.LocalBook.Profile
