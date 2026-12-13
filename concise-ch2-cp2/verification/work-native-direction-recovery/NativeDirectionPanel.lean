import NativeDirectionCover

/-! A direction can be moved by an incidence correspondence even when
representatives are not unique. Double-negated equality on matching
rows suffices to exclude a rectangle with distinct opposite sides. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open NativeIncidencePlane (Origin Radial Grid Same AddPoint)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y d o a b k : X}

def Thin (Q : X → X → Prop) := ∀ {x y}, SameRow Q x y → ¬ x≠y

structure Mobile (Q : X → X → Prop) (e f i : X) : Prop where
  tests : Seed.Incidence Q e f
  motion : Seed.Movements Q e
  reflection : Reflection Q e f i
  directions : Transitive Q e
  thin : Thin Q

theorem mobile_of_directed (d : Seed.Directed Q e f i) : Mobile Q e f i :=
  ⟨d.tests,d.motion,d.reflection,relabel_directions d.directions,
    fun rows ne => ne (d.separate rows)⟩

namespace Mobile
variable (m : Mobile Q e f i)
include m

theorem symmetric (x y : X) (edge : Q x y) : Q y x := by
  obtain ⟨_,_,g,sy,ry⟩ := m.directions y
  obtain ⟨_,sx⟩ := g.left x
  exact (g.edge sy sx).mpr ((m.tests.reverse _ _ (.inl ry)).mp ((g.edge sx sy).mp edge))

theorem displacement (ne : x≠y) (add : AddPoint Q e f x d y) : ¬ Origin Q d := by
  intro hd
  obtain ⟨_,_,_,_,_,_,gx,gd,ax,ay,gy⟩ := add
  have p := Seed.moves m.tests m.motion
  obtain ⟨rfl,rfl⟩ := p.point_labels m.reflection gd (m.tests.axis hd (zero_axis hd))
  rw [p.single hd ax (p.plus_zero gx.1 hd),p.single hd ay (p.plus_zero gx.2.1 hd)] at gy
  exact m.thin (m.tests.labels gx gy).1 ne

theorem vertical_of_zero (rd : Radial Q e d) (nd : ¬ Origin Q d) (ho : Origin Q o)
    (gk : Grid Q e f a b k) (s : Same Q k d o) : Origin Q a := by
  intro u hit
  have p := Seed.moves m.tests m.motion
  obtain ⟨t,rt,edge⟩ := p.radial_hit m.reflection m.tests.projection rd nd
  obtain ⟨v,_,gv,rv,_⟩ := m.tests.projection _ _ _ _ gk (fun bad => bad.1 u hit) rt
  have dv := (m.tests.reverse v d (.inl rd)).mp
    ((gv.2.2.1 d rd).mp ((m.tests.reverse t d (.inl rd)).mpr edge))
  exact ho v ((s v (swap_radial rv)).mp dv)

theorem no_box : ¬ Box Q := by
  rintro ⟨x,y,z,w,ne,nw,xz,yz,xw,yw⟩
  have p := m.tests
  have grid := Seed.moves p m.motion
  obtain ⟨o,ho⟩ := p.origin
  have sums := p.point_sum m.motion
  obtain ⟨d,add⟩ := sums.onto x y
  obtain ⟨S,d',g,sd,rd⟩ := m.directions d
  obtain ⟨o',so⟩ := g.left o
  have nd : ¬ Origin Q d' := fun h => m.displacement ne add ((g.origin sd).mpr h)
  have hz := (g.origin so).mp ho
  have vert {k k' : X} (sk : S k k') (xk : Q x k) (yk : Q y k) :
      ∃ b, Grid Q e f o' b k' := by
    have nk : ¬ Origin Q k := fun ok => ok x (m.symmetric x k xk)
    have same := sums.back nk add (sums.zero ho x).2 (p.chord yk xk)
    obtain ⟨_,b,gk⟩ := p.cover k'
    have ha := m.vertical_of_zero rd nd hz gk (g.same sk sd so same)
    exact ⟨b,grid.zero_unique ha hz ▸ gk⟩
  obtain ⟨x',sx⟩ := g.left x
  obtain ⟨_,sz⟩ := g.left z
  obtain ⟨_,sw⟩ := g.left w
  obtain ⟨_,gz⟩ := vert sz xz yz
  obtain ⟨_,gw⟩ := vert sw xw yw
  obtain ⟨_,_,gx⟩ := p.cover x'
  have eq := grid.radial_neighbor m.reflection (grid.full_rays m.reflection p.projection)
    gx.2.1 gz.2.1 gw.2.1
    ((p.test m.motion hz gx gz).mp ((g.edge sx sz).mp xz))
    ((p.test m.motion hz gx gw).mp ((g.edge sx sw).mp xw))
  have rows := (p.labels (eq ▸ gz) gw).1
  apply m.thin (x:=z) (y:=w) _ nw
  intro t
  obtain ⟨u,st⟩ := g.left t
  exact (g.edge sz st).trans ((rows u).trans (g.edge sw st).symm)

theorem panel : Seed.ReciprocalPanel Q e f i :=
  ⟨⟨m.no_box,Seed.moves m.tests m.motion,m.reflection,m.tests.projection⟩,
    fun _ hit => m.symmetric _ _ hit⟩

end Mobile
#print axioms Thin
#print axioms Mobile
#print axioms mobile_of_directed
#print axioms Mobile.symmetric
#print axioms Mobile.displacement
#print axioms Mobile.vertical_of_zero
#print axioms Mobile.no_box
#print axioms Mobile.panel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
