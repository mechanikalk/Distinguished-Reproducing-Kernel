import NativeLocalSpan

/-! Determinacy of the pairing and both normalized metric readings.
The proofs compare two witnesses directly. The norm on the first
axis detects the origin by cancellation against a nonempty row. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.PencilMoves
open NativeIncidencePlane (Origin Grid Radial Conjugate Times Pairing)
variable {X : Type} {Q : X → X → Prop} {e f i x y z w u v a b c d : X} {s : Bool}
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)

include p r

theorem point_labels (hx : Grid Q e f a b x) (hy : Grid Q e f c d x) :
    a=c ∧ b=d := by
  obtain ⟨o,ho⟩ := r.origin
  constructor
  · exact p.grid.strip_eq (fun t ht => (hy.2.2.1 t ht).trans (hx.2.2.1 t ht).symm)
      hy.1 ho (p.on_axis hx.1 ho)
  · apply p.grid.strip_eq _ hy.2.1 ho (p.on_axis hx.2.1 ho)
    obtain ⟨_,hu⟩ := p.make b a hx.2.1 hx.1
    obtain ⟨_,hv⟩ := p.make d c hy.2.1 hy.1
    intro t ht
    obtain ⟨_,hz⟩ := p.make o t (zero_axis ho) ht
    exact (p.grid.vertical_probe hy hv ho (p.on_axis ht ho) hz).trans
      (p.grid.vertical_probe hx hu ho (p.on_axis ht ho) hz).symm

private theorem conj_origin (h : Conjugate Q e f x y) : Origin Q x ↔ Origin Q y := by
  have o := r.origin
  obtain ⟨g,he,_,_,test⟩ := r
  have eq := ((Reflection.graph p.grid o p.make g he test x y).mp h).2
  exact eq.symm ▸ g.origin x

include pr

theorem norm_zero (h : Conjugate Q e f x y) (hz : Times Q e f x y z) :
    Origin Q z ↔ Origin Q x := by
  have origin := p.conj_origin r h
  have rays := p.full_rays r pr
  have mul (t : X) (ht : Origin Q t) : Times Q e f x t t :=
    ⟨x,e,p.on_axis h.1 ht,p.on_axis (.inl rfl) ht,h.1⟩
  constructor
  · intro ho a ha
    have eq := cancel_factor rays (fun o => o _ ha) hz (mul z ho)
    exact (origin.mpr (eq.symm ▸ ho)) _ ha
  · intro ho
    have ht := origin.mp ho
    exact (rays.single (mul y ht) hz) ▸ ht

theorem pairing_unique (h : Pairing Q e f x y z) (k : Pairing Q e f x y w) : z=w := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,_,_,_,_,_,hx,hy,ha,hb,hc,hd,hs⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,kx,ky,ka,kb,kc,kd,ks⟩ := k
  obtain ⟨rfl,rfl⟩ := p.point_labels r hx kx
  obtain ⟨rfl,rfl⟩ := p.point_labels r hy ky
  obtain rfl := r.functional p.grid r.origin p.make ha ka
  obtain rfl := r.functional p.grid r.origin p.make hb kb
  obtain rfl := (p.full_rays r pr).single hc kc
  obtain rfl := (p.full_rays r pr).single hd kd
  exact p.single ho hs ks

theorem axis_anisotropy (hx : Radial Q e x) (h : Pairing Q e f x x z) :
    Origin Q z ↔ Origin Q x := by
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨a,b,c,d,j,k,u,v,g,l,ha,hb,hc,hd,hs⟩ := h
  obtain ⟨rfl,rfl⟩ := p.point_labels r (p.on_axis hx ho) g
  obtain ⟨rfl,rfl⟩ := p.point_labels r (p.on_axis hx ho) l
  have hv := (p.norm_zero r pr hb hd).mpr ho
  have hn := p.norm_zero r pr ha hc
  obtain ⟨_,_,hu,_⟩ := hc
  have eq := p.single ho hs (p.plus_zero hu.2.1 hv)
  exact eq.symm ▸ hn

theorem form_unique (h : SignedForm Q e f s x y z) (k : SignedForm Q e f s x y w) :
    z=w := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,a,c⟩ := h
  obtain ⟨_,b,d⟩ := k
  obtain rfl := p.pairing_unique r pr a b
  cases s
  · exact p.cancel ho c d
  · exact p.single ho c d

theorem denominator_unique (h : Denominator Q e f s x y z) (k : Denominator Q e f s x y w) :
    z=w := by
  obtain ⟨_,a,_,b,c⟩ := h
  obtain ⟨_,d,_,j,k⟩ := k
  obtain rfl := p.form_unique r pr a d
  obtain rfl := p.form_unique r pr b j
  exact (p.full_rays r pr).single c k

theorem metric_unique (h : Metric Q e f s x y a b) (k : Metric Q e f s x y c d) :
    a=c ∧ b=d := by
  obtain ⟨_,ho⟩ := r.origin
  have g := p.full_rays r pr
  obtain ⟨u,hd,_,hv,_,hw,_,ht,_,hm,hs,hq⟩ := h
  obtain ⟨_,kd,_,kv,_,kw,_,kt,_,km,ks,kq⟩ := k
  obtain rfl := p.denominator_unique r pr hd kd
  have hn : ¬ Origin Q u := fun o => g.nonzero hv o (p.on_axis (zero_axis o) o)
  obtain rfl := g.unique hv kv hn
  obtain rfl := p.form_unique r pr hw kw
  obtain rfl := r.functional p.grid r.origin p.make ht kt
  obtain rfl := g.single hm km
  obtain rfl := g.single hs ks
  exact ⟨p.cancel ho hq kq,rfl⟩

#print axioms point_labels
#print axioms norm_zero
#print axioms axis_anisotropy
#print axioms pairing_unique
#print axioms form_unique
#print axioms denominator_unique
#print axioms metric_unique
end Concise.NativeIncidenceDiagram.PencilMoves
