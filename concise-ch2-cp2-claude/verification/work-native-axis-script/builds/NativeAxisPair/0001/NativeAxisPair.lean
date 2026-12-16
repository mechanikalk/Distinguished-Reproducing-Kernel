import NativeAxisMarks

/-! Compare marks by positive differences along the axis. Pairs are
ordered first by their sum and, within one sum, by their first mark.
A strictly larger sum puts the entire square beyond the earlier pair. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b s t u v w d k j n : X}

def Earlier (Q : X → X → Prop) (e f x y : X) :=
  ∃ k d, Mark Q e f k ∧ Plus Q e f k e d ∧ Plus Q e f x d y

variable (h : Three Q e f i)
include h

theorem Earlier.next (g : Earlier Q e f x y) (sx : Plus Q e f x e a)
    (sy : Plus Q e f y e b) : Earlier Q e f a b := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,mk,sk,xy⟩ := g
  exact ⟨_,_,mk,sk,p.commute ho (p.transport ho (p.commute ho xy) sx sy)⟩

theorem mark_compare (mx : Mark Q e f x) (my : Mark Q e f y) :
    x=y ∨ Earlier Q e f x y ∨ Earlier Q e f y x := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  refine mx.induction (fun a => ∀ b, Mark Q e f b →
    a=b ∨ Earlier Q e f a b ∨ Earlier Q e f b a) ?_ ?_ y my
  · intro o hz b mb
    rcases mb.cases with hb|⟨_,mc,sc⟩
    · exact .inl (p.zero_unique hz hb)
    · exact .inr (.inl ⟨_,_,mc,sc,p.commute ho (p.plus_zero mb.radial hz)⟩)
  · intro a u ma ih sa b mb
    rcases mb.cases with hb|⟨v,mv,sv⟩
    · exact .inr (.inr ⟨_,_,ma,sa,p.commute ho (p.plus_zero sa.1 hb)⟩)
    rcases ih v mv with rfl|lt|gt
    · exact .inl (p.single ho sa sv)
    · exact .inr (.inl (lt.next h sa sv))
    · exact .inr (.inr (gt.next h sv sa))

theorem Earlier.ne (g : Earlier Q e f x y) : x≠y := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  rintro rfl
  obtain ⟨_,_,mk,sk,loop⟩ := g
  exact mk.nonzero h sk (p.cancel ho (p.plus_zero loop.1 ho) loop ▸ ho)

private theorem extend_gap (mk : Mark Q e f k) (sk : Plus Q e f k e d)
    (ma : Mark Q e f a) :
    ∃ j n, Mark Q e f j ∧ Plus Q e f j e n ∧ Plus Q e f a d n := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,sum⟩ := p.sum_exists ho ma.radial mk.radial
  obtain ⟨_,inc⟩ := p.sum_exists ho sum.1 (.inl rfl)
  exact ⟨_,_,ma.add h mk sum,inc,p.transport ho sum sk inc⟩

theorem Earlier.left (g : Earlier Q e f x y) (ma : Mark Q e f a)
    (s : Plus Q e f z a x) : Earlier Q e f z y := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,_,mk,sk,xy⟩ := g
  obtain ⟨_,_,mj,sj,ad⟩ := extend_gap h mk sk ma
  exact ⟨_,_,mj,sj,p.regroup r pr h.no_box s ad xy⟩

theorem Earlier.right (g : Earlier Q e f x y) (ma : Mark Q e f a)
    (s : Plus Q e f y a z) : Earlier Q e f x z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,mk,sk,xy⟩ := g
  obtain ⟨_,_,mj,sj,ad⟩ := extend_gap h mk sk ma
  exact ⟨_,_,mj,sj,p.regroup r pr h.no_box xy (p.commute ho ad) s⟩

theorem Earlier.translate (g : Earlier Q e f x y) (ax : Plus Q e f a x u)
    (ay : Plus Q e f a y v) : Earlier Q e f u v := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,mk,sk,xy⟩ := g
  obtain ⟨_,ud⟩ := p.sum_exists ho ax.1 sk.1
  exact ⟨_,_,mk,sk,p.add_assoc r pr h.no_box ax xy ud ay ▸ ud⟩

/-- Write t = s + d and d = k + 1. Then t² = s² + sd + kt + t.
The last term already exceeds the first component x of the earlier
pair. Both of the other extra terms are marks. -/
theorem square_gap (mx : Mark Q e f x) (my : Mark Q e f y) (xy : Plus Q e f x y s)
    (gap : Earlier Q e f s t) (ss : Times Q e f s s u)
    (tt : Times Q e f t t v) (ux : Plus Q e f u x w) :
    Earlier Q e f w v := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have ms := mx.add h my xy
  have xt := gap.left h my xy
  obtain ⟨_,_,mk,inc,st⟩ := gap
  have md := mk.step inc
  have mt := ms.add h md st
  obtain ⟨_,sd⟩ := p.product_exists r pr ms.radial md.radial
  obtain ⟨_,st'⟩ := p.product_exists r pr ms.radial mt.radial
  obtain ⟨_,kt⟩ := p.product_exists r pr mk.radial mt.radial
  obtain ⟨_,dt⟩ := p.product_exists r pr md.radial mt.radial
  have st_sum := p.left_dist r pr h.no_box st ss sd st'
  have dt_sum := p.right_dist r pr h.no_box inc kt (p.one_times mt.radial) dt
  have tt_sum := p.right_dist r pr h.no_box st st' dt tt
  obtain ⟨_,udt⟩ := p.sum_exists ho (ms.mul h ms ss).radial (md.mul h mt dt).radial
  have end_sum := p.regroup r pr h.no_box (p.commute ho st_sum) udt tt_sum
  have xdt := xt.right h (mk.mul h mt kt) (p.commute ho dt_sum)
  exact (xdt.translate h ux udt).right h (ms.mul h md sd) (p.commute ho end_sum)

theorem cell_injective (p : Cell Q e f x y z) (q : Cell Q e f a b z) : x=a ∧ y=b := by
  obtain ⟨_,m,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨mx,my,_,_,_,xy,ss,ux,inc⟩ := p
  obtain ⟨ma,mb,_,_,_,ab,tt,va,next⟩ := q
  obtain rfl := m.cancel ho (m.commute ho inc) (m.commute ho next)
  rcases mark_compare h (mx.add h my xy) (ma.add h mb ab) with rfl|lt|gt
  · obtain rfl := (m.full_rays r pr).single ss tt
    obtain rfl := m.cancel ho ux va
    exact ⟨rfl,m.cancel ho xy ab⟩
  · exact False.elim (((square_gap h mx my xy lt ss tt ux).right h ma va).ne h rfl)
  · exact False.elim (((square_gap h ma mb ab gt tt ss va).right h mx ux).ne h rfl)

#print axioms Earlier
#print axioms Earlier.next
#print axioms mark_compare
#print axioms Earlier.ne
#print axioms extend_gap
#print axioms Earlier.left
#print axioms Earlier.right
#print axioms Earlier.translate
#print axioms square_gap
#print axioms cell_injective
end Concise.NativeIncidenceDiagram.LocalBook.Axis
