import NativePolarSeparation
import NativePolarEdge

/-! A pair of Cauchy sequences can be read in either marked
solution. The two readings agree on incidence, and every marked
incidence bijection must carry one reading to the other. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Grid)
open NativeCauchyScalars (Sequence Equivalent sequenceConstant constant)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y : X} {a b c : Y} {A B C D : Sequence}

def GridReading (Q : X → X → Prop) (e f i : X) (A B : Sequence) (x : X) :=
  ∃ u v, Grid Q e f u v x ∧ Tracks Q e f i A u ∧ Tracks Q e f i B v

namespace Relabel
variable (r : Relabel Q R)
include r

theorem transport_draw {t : GaussianTerm} (ht : t.Draw Q e f i x) :
    t.Draw R (r.send e) (r.send f) (r.send i) (r.send x) := by
  induction t generalizing x with
  | zero => exact (r.origin x).mp ht
  | one => exact congrArg r.send (show x=e from ht)
  | imag => exact congrArg r.send (show x=i from ht)
  | neg _ ih =>
    obtain ⟨u,hu,m⟩ := ht
    exact ⟨_,ih hu,(r.opposite e f u x).mp m⟩
  | add _ _ ih jh =>
    obtain ⟨u,hu,v,hv,m⟩ := ht
    exact ⟨_,ih hu,_,jh hv,(r.plus e f u v x).mp m⟩
  | mul _ _ ih jh =>
    obtain ⟨u,hu,v,hv,m⟩ := ht
    exact ⟨_,ih hu,_,jh hv,(r.times e f u v x).mp m⟩
  | inv _ ih =>
    obtain ⟨u,hu,m⟩ := ht
    exact ⟨_,ih hu,(r.inverse e f u x).mp m⟩

theorem transport_tracks (h : Tracks Q e f i A x) :
    Tracks R (r.send e) (r.send f) (r.send i) A (r.send x) := by
  obtain ⟨u,hu,lim⟩ := h
  refine ⟨fun n => r.send (u n),?_,?_⟩
  · intro n
    obtain ⟨t,ht,hx⟩ := hu n
    exact ⟨t,ht,r.transport_draw hx⟩
  · intro q hq
    obtain ⟨N,hN⟩ := lim q hq
    refine ⟨N,fun n hn => ?_⟩
    rcases hN n hn with eq|⟨d,s,w,t,l,hd,⟨v,hv,vs⟩,⟨z,hz,zt⟩,hl,k,hk,g⟩
    · exact .inl (congrArg r.send eq)
    · exact .inr ⟨_,_,_,_,_,(r.difference e f (u n) x d).mp hd,
        ⟨_,(r.conjugate e f d v).mp hv,(r.times e f v d s).mp vs⟩,
        ⟨_,(r.conjugate e f w z).mp hz,(r.times e f z w t).mp zt⟩,
        (r.plus e f s t l).mp hl,k,hk,r.transport_draw g⟩

theorem transport_reading (h : GridReading Q e f i A B x) :
    GridReading R (r.send e) (r.send f) (r.send i) A B (r.send x) := by
  obtain ⟨u,v,g,hu,hv⟩ := h
  exact ⟨_,_,(r.grid e f u v x).mp g,r.transport_tracks hu,r.transport_tracks hv⟩

end Relabel

namespace LocalBook.Three
variable (h : Three Q e f i)
include h

theorem read_grid (x : X) : ∃ A B, GridReading Q e f i A B x := by
  obtain ⟨u,v,g⟩ := h.point.grid.cover x
  obtain ⟨A,hu⟩ := h.track_axis g.1
  obtain ⟨B,hv⟩ := h.track_axis g.2.1
  exact ⟨A,B,u,v,g,hu,hv⟩

theorem realize_grid (A B : Sequence) : ∃ x, GridReading Q e f i A B x := by
  obtain ⟨u,hu⟩ := h.track_total A
  obtain ⟨v,hv⟩ := h.track_total B
  obtain ⟨_,_,cu⟩ := h.track_star hu
  obtain ⟨_,_,cv⟩ := h.track_star hv
  obtain ⟨x,hx⟩ := h.ground.2.moves.make u v cu.1 cv.1
  exact ⟨x,u,v,hx,hu,hv⟩

theorem reading_eq (hx : GridReading Q e f i A B x) (hy : GridReading Q e f i C D y) :
    x=y ↔ Equivalent A.values C.values ∧ Equivalent B.values D.values := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨u,v,gx,hu,hv⟩ := hx
  obtain ⟨w,z,gy,hw,hz⟩ := hy
  constructor
  · rintro rfl
    obtain ⟨uw,vz⟩ := p.point_labels r gx gy
    exact ⟨(h.track_exact hu hw).mpr uw,(h.track_exact hv hz).mpr vz⟩
  · rintro ⟨ac,bd⟩
    obtain rfl := h.track_agree hu hw ac
    obtain rfl := h.track_agree hv hz bd
    exact p.grid_unique r s h.no_box gx gy

theorem reading_unique (hx : GridReading Q e f i A B x) (hy : GridReading Q e f i A B y) :
    x=y := (h.reading_eq hx hy).mpr
  ⟨NativeCauchyScalars.equivalent_refl _,NativeCauchyScalars.equivalent_refl _⟩

theorem reading_edge (hx : GridReading Q e f i A B x) (hy : GridReading Q e f i C D y) :
    Q x y ↔ Equivalent (formSequence true A B C D).values (constant 0) := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,_,gx,ta,tb⟩ := hx
  obtain ⟨_,_,gy,tc,td⟩ := hy
  obtain ⟨z,hz⟩ := p.pairing_exists r s x y
  obtain ⟨w,tw,hw⟩ := h.track_add Written.one.tracks (h.track_pairing gx gy ta tb tc td hz)
  apply (h.edge_pairing hz).trans
  apply Iff.trans _ (h.track_zero tw).symm
  constructor
  · rintro ⟨o,ho,add⟩
    exact p.single ho add hw ▸ ho
  · exact fun ho => ⟨w,ho,hw⟩

theorem reading_marks :
    GridReading Q e f i (sequenceConstant 1) (sequenceConstant 0) e ∧
    GridReading Q e f i (sequenceConstant 0) (sequenceConstant 1) f ∧
    GridReading Q e f i (sequenceConstant NativeGaussianRational.imag) (sequenceConstant 0) i := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  have zero : Tracks Q e f i (sequenceConstant 0) o := (Written.zero ho).tracks
  obtain ⟨_,_,ci⟩ := h.track_star Written.imag.tracks
  exact ⟨⟨e,o,p.on_axis (.inl rfl) ho,Written.one.tracks,zero⟩,
    ⟨o,e,(p.full_rays r s).mark _ ho,zero,Written.one.tracks⟩,
    ⟨i,o,p.on_axis ci.1 ho,Written.imag.tracks,zero⟩⟩

/-- The selected representatives give a total map. Equality and incidence
are both detected on the sequences, and every other marked relabeling
transports those same readings. -/
theorem rigidity (h' : Three R a b c) :
    ∃ r : Relabel Q R, r.send e=a ∧ r.send f=b ∧ r.send i=c ∧
      ∀ u : Relabel Q R, u.send e=a → u.send f=b → u.send i=c → u.send=r.send := by
  have image (x : X) : ∃ y, ∃ A B, GridReading Q e f i A B x ∧ GridReading R a b c A B y := by
    obtain ⟨A,B,hx⟩ := h.read_grid x
    obtain ⟨y,hy⟩ := h'.realize_grid A B
    exact ⟨y,A,B,hx,hy⟩
  let m (x : X) := Classical.choose (image x)
  have pair (x) : ∃ A B, GridReading Q e f i A B x ∧ GridReading R a b c A B (m x) :=
    Classical.choose_spec (image x)
  have fixed {x : X} {y : Y} {A B} (hx : GridReading Q e f i A B x)
      (hy : GridReading R a b c A B y) : m x=y := by
    obtain ⟨_,_,g,k⟩ := pair x
    exact (h'.reading_eq k hy).mpr ((h.reading_eq g hx).mp rfl)
  have inj {x y} (eq : m x=m y) : x=y := by
    obtain ⟨_,_,gx,kx⟩ := pair x
    obtain ⟨_,_,gy,ky⟩ := pair y
    exact (h.reading_eq gx gy).mpr ((h'.reading_eq kx ky).mp eq)
  have onto (y : Y) : ∃ x, m x=y := by
    obtain ⟨A,B,hy⟩ := h'.read_grid y
    obtain ⟨x,hx⟩ := h.realize_grid A B
    exact ⟨x,fixed hx hy⟩
  have respects (x y) : Q x y ↔ R (m x) (m y) := by
    obtain ⟨_,_,gx,kx⟩ := pair x
    obtain ⟨_,_,gy,ky⟩ := pair y
    exact (h.reading_edge gx gy).trans (h'.reading_edge kx ky).symm
  obtain ⟨he,hf,hi⟩ := h.reading_marks
  obtain ⟨ha,hb,hc⟩ := h'.reading_marks
  refine ⟨⟨m,inj,onto,respects⟩,fixed he ha,fixed hf hb,fixed hi hc,?_⟩
  intro u ue uf ui
  funext x
  obtain ⟨A,B,hx⟩ := h.read_grid x
  have k := u.transport_reading hx
  rw [ue,uf,ui] at k
  exact (fixed hx k).symm

#print axioms Relabel.transport_draw
#print axioms Relabel.transport_tracks
#print axioms Relabel.transport_reading
#print axioms read_grid
#print axioms realize_grid
#print axioms reading_eq
#print axioms reading_edge
#print axioms reading_marks
#print axioms rigidity
end LocalBook.Three
end Concise.NativeIncidenceDiagram
