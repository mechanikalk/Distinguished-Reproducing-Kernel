import GapEntry

/- Endpoints of code streams are read one sample at a time. Only the
   target needs to supply a stream of representatives. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid)
open NativeIncidenceDiagram (GaussianCode PointEncoded PointRapidTo PointTends)

variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x : X} {a b c p : Y} {C : Nat → GaussianCode}

/-- A live fast code on the second plane has an endpoint on the first.
    There is no requirement that the first plane emit those samples. -/
def Receives (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop) (a b c : Y) :=
  ∀ C, Fast R a b C → (∃ V, Realizes R a b c C V) → ∃ x, Flow.Tends Q e f i C x

theorem endpoint_radial (h : Three Q e f i) (t : Flow.Tends Q e f i C x) : Radial Q e x := by
  obtain ⟨z,pos,_⟩ := (Flow.positive_code h e).mp ((Flow.positive_iff h e).mpr h.ratio_unit)
  obtain ⟨N,tail⟩ := t z pos
  obtain ⟨u,enc⟩ := encode h (C N)
  rcases tail N (Nat.le_refl N) u enc with eq | ⟨_,_,_,_,_,diff,_⟩
  · obtain ⟨_,_,draw⟩ := enc
    exact eq ▸ term_axis h draw
  obtain ⟨_,_,grid,_,_⟩ := diff.2
  exact grid.1

/-- Each target representative can be lifted separately to test a tail.
    The code and the endpoint need no speed or liveness assumption here. -/
theorem transfer_tends (h : Three Q e f i) (k : Three R a b c)
    (d : Profile.Covers Q e f i R a b c) (l : Link Q e f i R a b c x p)
    (t : Flow.Tends Q e f i C x) : Flow.Tends R a b c C p := by
  intro z pos
  obtain ⟨N,tail⟩ := t z ((d.positive h k z).mpr pos)
  refine ⟨N,fun n hn v enc => ?_⟩
  obtain ⟨u,draw,g⟩ := d.codes h k enc
  rcases tail n hn u draw with eq | close
  · exact .inl (g.unique k (eq.symm ▸ l))
  exact .inr (d.within h k g l close)

theorem receives_of_covers (h : Three Q e f i) (k : Three R a b c)
    (rev : Profile.Covers R a b c Q e f i) : Receives Q e f i R a b c := by
  rintro C fast ⟨V,enc⟩
  obtain ⟨p,t⟩ := k.point.limits.finish (u:=V) ⟨C,enc,fast⟩
  have lim := (Flow.tends_iff k enc).mpr t
  obtain ⟨x,g⟩ := rev.total k p (endpoint_radial k lim)
  exact ⟨x,transfer_tends k h rev g lim⟩

theorem link_at_endpoint (h : Three Q e f i) (k : Three R a b c)
    (d : Profile.Covers Q e f i R a b c) {V : Nat → Y} (enc : Realizes R a b c C V)
    (hv : PointRapidTo R a b c V p) (lim : Flow.Tends Q e f i C x) :
    Link Q e f i R a b c x p := by
  obtain ⟨q,g⟩ := d.total h x (endpoint_radial h lim)
  have t := (Flow.tends_iff k enc).mp (transfer_tends h k d g lim)
  obtain ⟨_,moves,mirror,_,test⟩ := k.ground
  obtain ⟨_,ho⟩ := mirror.origin
  have axis (n : Nat) : Radial R a (V n) := by
    obtain ⟨_,_,draw⟩ := enc n
    exact term_axis k draw
  have eq := (test.separate moves ho (zero_rapid k ho) hv t axis).2
  exact eq.symm ▸ g

theorem reverse_covers_iff_endpoints (h : Three Q e f i) (k : Three R a b c)
    (d : Profile.Covers Q e f i R a b c) :
    Profile.Covers R a b c Q e f i ↔ Receives Q e f i R a b c := by
  refine ⟨receives_of_covers h k, fun get => (d.arrivals_iff h k).mp ?_⟩
  rintro p _ ⟨V,hv⟩
  obtain ⟨C,enc,fast⟩ := hv.1
  obtain ⟨x,t⟩ := get C fast ⟨V,enc⟩
  exact ⟨x,link_at_endpoint h k d enc hv t⟩

/-- Every marked comparison agrees pointwise on incidence rows. -/
theorem comparison_iff_endpoints (h : Three Q e f i) (k : Three R a b c)
    (d : Profile.Covers Q e f i R a b c) :
    (∃ G, Profile.Compares Q e f i R a b c G ∧
      ∀ H, Profile.Compares Q e f i R a b c H →
        ∀ x p q, G x p → H x q → SameRow R p q) ↔ Receives Q e f i R a b c := by
  apply Iff.trans _ (reverse_covers_iff_endpoints h k d)
  constructor
  · rintro ⟨_,g,_⟩
    exact g.flip.covers k h
  intro rev
  have table : SameTable Q e f i R a b c := ⟨d,rev⟩
  have g := table.compare h k
  exact ⟨_,g,fun _ u _ _ _ => g.agree u h k⟩

#print axioms Receives
#print axioms endpoint_radial
#print axioms transfer_tends
#print axioms receives_of_covers
#print axioms link_at_endpoint
#print axioms reverse_covers_iff_endpoints
#print axioms comparison_iff_endpoints

/- No initial inclusion of the profile tables is needed if we also
   compare incidence at the named grid points. One live stream suffices
   for each coordinate. Its polar supplies the opposite end of a contact. -/
open NativeIncidencePlane (Opposite Pairing)
open NativeIncidenceDiagram (PointReached)
open PencilMoves (zero_axis)

def SharedEndpoint (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop) (a b c : Y)
    (x : X) (p : Y) :=
  ∃ C, Flow.Tends Q e f i C x ∧ Flow.Tends R a b c C p ∧
    ((Fast Q e f C ∧ ∃ U, Realizes Q e f i C U) ∨
     (Fast R a b C ∧ ∃ V, Realizes R a b c C V))

def EndpointAxis (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop) (a b c : Y)
    (x : X) (p : Y) :=
  SharedEndpoint Q e f i R a b c x p ∨
    ∃ y q, SharedEndpoint Q e f i R a b c y q ∧
      Radial Q e x ∧ Radial R a p ∧ Q y x ∧ R q p

def EndpointGrid (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop) (a b c : Y)
    (z : X) (r : Y) :=
  ∃ x y p q, Grid Q e f x y z ∧ Grid R a b p q r ∧
    EndpointAxis Q e f i R a b c x p ∧ EndpointAxis Q e f i R a b c y q

def EndpointIncidence (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop) (a b c : Y) :=
  ∀ {x y p q}, EndpointGrid Q e f i R a b c x p →
    EndpointGrid Q e f i R a b c y q → (Q x y ↔ R p q)

theorem SharedEndpoint.flip (d : SharedEndpoint Q e f i R a b c x p) :
    SharedEndpoint R a b c Q e f i p x := by
  obtain ⟨C,t,u,v⟩ := d
  exact ⟨C,u,t,v.elim Or.inr Or.inl⟩

theorem EndpointAxis.flip (d : EndpointAxis Q e f i R a b c x p) :
    EndpointAxis R a b c Q e f i p x := by
  rcases d with g | ⟨y,q,g,u,v,h,l⟩
  · exact .inl g.flip
  exact .inr ⟨q,y,g.flip,v,u,l,h⟩

theorem EndpointGrid.flip (d : EndpointGrid Q e f i R a b c x p) :
    EndpointGrid R a b c Q e f i p x := by
  obtain ⟨_,_,_,_,u,v,h,l⟩ := d
  exact ⟨_,_,_,_,v,u,h.flip,l.flip⟩

theorem EndpointIncidence.flip (d : EndpointIncidence Q e f i R a b c) :
    EndpointIncidence R a b c Q e f i :=
  fun u v => (d u.flip v.flip).symm

theorem SharedEndpoint.link (g : SharedEndpoint Q e f i R a b c x p)
    (h : Three Q e f i) (k : Three R a b c) (d : SameTable Q e f i R a b c) :
    Link Q e f i R a b c x p := by
  obtain ⟨C,t,u,live⟩ := g
  rcases live with ⟨fast,U,enc⟩ | ⟨fast,V,enc⟩
  · exact (link_at_endpoint k h d.2 enc ⟨⟨C,enc,fast⟩,(Flow.tends_iff h enc).mp t⟩ u).flip
  exact link_at_endpoint h k d.1 enc ⟨⟨C,enc,fast⟩,(Flow.tends_iff k enc).mp u⟩ t

theorem EndpointAxis.link (g : EndpointAxis Q e f i R a b c x p)
    (h : Three Q e f i) (k : Three R a b c) (d : SameTable Q e f i R a b c) :
    Link Q e f i R a b c x p := by
  rcases g with g | ⟨y,q,l,rx,rp,yx,qp⟩
  · exact g.link h k d
  obtain ⟨r,m⟩ := d.1.total h x rx
  have u := l.link h k d
  exact polar_single k u.2.1 m.2.1 rp ((d.1.axis_incident h k u m).mp yx) qp ▸ m

theorem EndpointGrid.matches (g : EndpointGrid Q e f i R a b c x p)
    (h : Three Q e f i) (k : Three R a b c) (d : SameTable Q e f i R a b c) :
    Profile.Matches Q e f i x R a b c p := by
  obtain ⟨_,_,_,_,u,v,l,m⟩ := g
  exact ⟨_,_,_,_,u,v,(l.link h k d).2.2,(m.link h k d).2.2⟩

theorem endpoint_of_common (h : Three Q e f i) (k : Three R a b c)
    (g : Profile.Common Q e f i R a b c x p) : EndpointAxis Q e f i R a b c x p := by
  obtain ⟨z,hx,hp⟩ := (common_iff_code h k).mp g
  exact .inl ⟨fun _ => z,
    fun _ _ => ⟨0,fun _ _ _ u => .inl (h.code_unique u hx)⟩,
    fun _ _ => ⟨0,fun _ _ _ v => .inl (k.code_unique v hp)⟩,
    .inl ⟨fun n _ _ _ _ => h.self_near z n,fun _ => x,fun _ => hx⟩⟩

/-- The edge from (x,−1) to (1,1) tests x=0. -/
theorem endpoint_zero_probe (h : Three Q e f i) {r s t : X}
    (neg : Opposite Q e f e r) (g : Grid Q e f x r s) (v : Grid Q e f e e t) :
    Q s t ↔ Origin Q x := by
  obtain ⟨_,m,w,_,_⟩ := h.ground
  obtain ⟨o,ho,add⟩ := neg
  obtain ⟨z,sum⟩ := m.sum_exists ho g.1 g.2.1
  have pair : Pairing Q e f s t z :=
    ⟨_,_,_,_,_,_,_,_,g,v,m.conj_unit w,m.conj_unit w,
      m.times_one w g.1,m.times_one w g.2.1,sum⟩
  apply (h.edge_pairing pair).trans
  constructor
  · rintro ⟨l,hl,other⟩
    have eq := m.cancel ho (m.zero_unique hl ho ▸ other) add
    have xo := m.cancel ho (eq ▸ m.commute ho sum) (m.plus_zero g.2.1 ho)
    exact xo.symm ▸ ho
  intro hx
  have eq := m.single ho (m.commute ho (m.plus_zero g.2.1 hx)) sum
  exact ⟨o,ho,eq ▸ add⟩

theorem EndpointIncidence.zero (d : EndpointIncidence Q e f i R a b c)
    (h : Three Q e f i) (k : Three R a b c) (g : EndpointAxis Q e f i R a b c x p)
    (rx : Radial Q e x) (rp : Radial R a p) : Origin Q x ↔ Origin R p := by
  obtain ⟨_,m,w,_,_⟩ := h.ground
  obtain ⟨_,n,u,_,_⟩ := k.ground
  obtain ⟨o,ho⟩ := w.origin
  obtain ⟨l,hl⟩ := u.origin
  obtain ⟨r,add⟩ := m.solve ho (.inl rfl) (zero_axis ho)
  obtain ⟨s,sum⟩ := n.solve hl (.inl rfl) (zero_axis hl)
  have neg := Profile.Common.of_draw h k (x:=r) (p:=s) (t:=.neg .one)
    ⟨e,rfl,o,ho,add⟩ ⟨a,rfl,l,hl,sum⟩
  have one := endpoint_of_common h k (Profile.Common.unit h k)
  obtain ⟨_,g1⟩ := m.make x r rx neg.axis
  obtain ⟨_,g2⟩ := n.make p s rp neg.flip.axis
  obtain ⟨_,v1⟩ := m.make e e (.inl rfl) (.inl rfl)
  obtain ⟨_,v2⟩ := n.make a a (.inl rfl) (.inl rfl)
  exact (endpoint_zero_probe h ⟨o,ho,add⟩ g1 v1).symm.trans
    ((d ⟨_,_,_,_,g1,g2,g,endpoint_of_common h k neg⟩ ⟨_,_,_,_,v1,v2,one,one⟩).trans
      (endpoint_zero_probe k ⟨l,hl,sum⟩ g2 v2))

#print axioms SharedEndpoint
#print axioms EndpointAxis
#print axioms EndpointGrid
#print axioms EndpointIncidence
#print axioms SharedEndpoint.flip
#print axioms EndpointAxis.flip
#print axioms EndpointGrid.flip
#print axioms EndpointIncidence.flip
#print axioms SharedEndpoint.link
#print axioms EndpointAxis.link
#print axioms EndpointGrid.matches
#print axioms endpoint_of_common
#print axioms endpoint_zero_probe
#print axioms EndpointIncidence.zero

theorem Receives.reached (get : Receives Q e f i R a b c)
    (k : Three R a b c) (arr : PointReached R a b c p) :
    ∃ x, SharedEndpoint Q e f i R a b c x p := by
  obtain ⟨V,hv⟩ := arr
  obtain ⟨C,enc,fast⟩ := hv.1
  obtain ⟨x,t⟩ := get C fast ⟨V,enc⟩
  exact ⟨x,C,t,(Flow.tends_iff k enc).mpr hv.2,.inr ⟨fast,V,enc⟩⟩

theorem EndpointIncidence.axis (d : EndpointIncidence Q e f i R a b c)
    (h : Three Q e f i) (k : Three R a b c) (get : Receives Q e f i R a b c)
    (rp : Radial R a p) : ∃ x, Radial Q e x ∧ EndpointAxis Q e f i R a b c x p := by
  obtain ⟨_,m,w,s,_⟩ := h.ground
  obtain ⟨_,n,u,t,l⟩ := k.ground
  rcases n.origin_split u rp with op | np
  · obtain ⟨o,ho⟩ := w.origin
    exact ⟨o,zero_axis ho,endpoint_of_common h k (Profile.Common.zero h k ho op)⟩
  obtain ⟨q,rq,pq⟩ := n.radial_hit u t rp np
  rcases l.hit p q rp rq pq with hp | hq
  · obtain ⟨x,g⟩ := get.reached k hp
    obtain ⟨_,lim,_⟩ := id g
    exact ⟨x,endpoint_radial h lim,.inl g⟩
  obtain ⟨y,g⟩ := get.reached k hq
  obtain ⟨_,lim,_⟩ := id g
  have ry := endpoint_radial h lim
  have qp := n.grid.reverse _ _ rq pq
  have ny : ¬ Origin Q y := fun oy => (d.zero h k (.inl g) ry rq).mp oy p qp
  obtain ⟨x,rx,yx⟩ := m.radial_hit w s ry ny
  exact ⟨x,rx,.inr ⟨y,q,g,rx,rp,yx,qp⟩⟩

theorem EndpointIncidence.grid (d : EndpointIncidence Q e f i R a b c)
    (h : Three Q e f i) (k : Three R a b c) (get : Receives Q e f i R a b c) (p : Y) :
    ∃ x, EndpointGrid Q e f i R a b c x p := by
  obtain ⟨u,v,g⟩ := k.ground.2.moves.grid.cover p
  obtain ⟨x,rx,l⟩ := d.axis h k get g.1
  obtain ⟨y,ry,m⟩ := d.axis h k get g.2.1
  obtain ⟨_,z⟩ := h.ground.2.moves.make x y rx ry
  exact ⟨_,_,_,_,_,z,g,l,m⟩

theorem EndpointIncidence.compare (d : EndpointIncidence Q e f i R a b c)
    (h : Three Q e f i) (k : Three R a b c) (get : Receives Q e f i R a b c)
    (give : Receives R a b c Q e f i) :
    Profile.Compares Q e f i R a b c (EndpointGrid Q e f i R a b c) := by
  refine ⟨⟨?_,d.grid h k get,fun u v => d u v⟩,?_⟩
  · intro x
    obtain ⟨p,g⟩ := EndpointIncidence.grid (EndpointIncidence.flip d) k h give x
    exact ⟨p,g.flip⟩
  obtain ⟨_,m,w,s,_⟩ := h.ground
  obtain ⟨_,n,u,t,_⟩ := k.ground
  obtain ⟨o,ho⟩ := w.origin
  obtain ⟨l,hl⟩ := u.origin
  have zero := endpoint_of_common h k (Profile.Common.zero h k ho hl)
  have one := endpoint_of_common h k (Profile.Common.unit h k)
  have im := Profile.Common.imag h k
  exact ⟨⟨e,o,a,l,m.on_axis (.inl rfl) ho,n.on_axis (.inl rfl) hl,one,zero⟩,
    ⟨o,e,l,a,m.mark_from_projection s (m.unit_from_reflection w) ho,
      n.mark_from_projection t (n.unit_from_reflection u) hl,zero,one⟩,
    ⟨i,o,c,l,m.on_axis im.axis ho,n.on_axis im.flip.axis hl,endpoint_of_common h k im,zero⟩⟩

/-- An exact criterion on two arbitrary solutions. In addition to endpoint
    existence in both directions, this checks incidence at the paired
    grids. No table inclusion or comparison is assumed. -/
theorem same_table_iff_endpoint_incidence (h : Three Q e f i) (k : Three R a b c) :
    SameTable Q e f i R a b c ↔
      Receives Q e f i R a b c ∧ Receives R a b c Q e f i ∧ EndpointIncidence Q e f i R a b c := by
  constructor
  · intro table
    exact ⟨receives_of_covers h k table.2,receives_of_covers k h table.1,
      fun u v => table.1.incident h k (u.matches h k table) (v.matches h k table)⟩
  rintro ⟨get,give,d⟩
  exact (Profile.comparison_iff h k).mp ⟨_,d.compare h k get give⟩

#print axioms Receives.reached
#print axioms EndpointIncidence.axis
#print axioms EndpointIncidence.grid
#print axioms EndpointIncidence.compare
#print axioms same_table_iff_endpoint_incidence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
