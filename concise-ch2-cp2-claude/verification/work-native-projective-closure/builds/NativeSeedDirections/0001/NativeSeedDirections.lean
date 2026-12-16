import NativeSeedLines
import NativeSeedLimits
/-! What can be deduced from the action on directions before taking limits.
A choice of a simultaneous family of rotations is never required. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}


def Directions (Q : X → X → Prop) (e : X) :=
  ∀ x, ∃ g : Relabel Q Q, Radial Q e (g.send x)

structure Directed (Q : X → X → Prop) (e f i : X) : Prop where
  tests : Incidence Q e f
  motion : Movements Q e
  reflection : Reflection Q e f i
  directions : Directions Q e

theorem Directions.loops (d : Directions Q e) :
    (∀ x, ¬ Q x x) ↔ ∀ x, Radial Q e x → ¬ Q x x := by
  refine ⟨fun h x _ => h x,?_⟩
  intro h x edge
  obtain ⟨g,rg⟩ := d x
  exact h _ rg ((g.respects x x).mp edge)

namespace Directed
variable (h : Directed Q e f i)
include h

theorem symmetric (x y : X) : Q x y → Q y x := by
  obtain ⟨g,rg⟩ := h.directions y
  exact fun hit => (g.respects y x).mpr ((h.tests.reverse _ _ (.inl rg)).mp
    ((g.respects x y).mp hit))

theorem separate (s : SameRow Q x y) : x=y := by
  obtain ⟨g,rg⟩ := h.directions x
  obtain ⟨o,ho⟩ := h.tests.origin
  obtain ⟨_,_,gy⟩ := h.tests.cover (g.send y)
  have eq : SameRow Q (g.send x) (g.send y) := by
    intro z
    obtain ⟨t,rfl⟩ := g.onto z
    exact (g.respects x t).symm.trans ((s t).trans (g.respects y t))
  obtain ⟨rfl,rfl⟩ := h.tests.coords h.motion (h.tests.axis ho rg) gy eq
  exact g.inj (h.tests.strip _ _ _ ho gy).symm

theorem stable : StableEquality X :=
  (moves h.tests h.motion).stable_of_grid h.reflection
    (fun _ _ _ _ gx gy => h.separate (h.tests.labels gx gy).1)

theorem displacement (ne : x≠y) (add : AddPoint Q e f x d y) : ¬ Origin Q d := by
  intro hd
  obtain ⟨_,_,_,_,_,_,gx,gd,ax,ay,gy⟩ := add
  have p := moves h.tests h.motion
  obtain ⟨rfl,rfl⟩ := p.point_labels h.reflection gd (h.tests.axis hd (zero_axis hd))
  rw [p.single hd ax (p.plus_zero gx.1 hd),p.single hd ay (p.plus_zero gx.2.1 hd)] at gy
  exact ne (h.separate (h.tests.labels gx gy).1)

theorem vertical_of_zero (rd : Radial Q e d) (nd : ¬ Origin Q d) (ho : Origin Q o)
    (gk : Grid Q e f a b k) (s : Same Q k d o) : Origin Q a := by
  intro u hit
  obtain ⟨t,rt,edge⟩ := (moves h.tests h.motion).radial_hit h.reflection h.tests.projection rd nd
  obtain ⟨v,_,gv,rv,_⟩ := h.tests.projection _ _ _ _ gk (fun bad => bad.1 u hit) rt
  have rk : Radial Q k v := rv.elim (fun eq => .inl eq.symm)
    (fun no => .inr (fun ⟨t,i,j⟩ => no ⟨t,j,i⟩))
  have dv := (h.tests.reverse v d (.inl rd)).mp
    ((gv.2.2.1 d rd).mp ((h.tests.reverse t d (.inl rd)).mpr edge))
  exact ho v ((s v rk).mp dv)

theorem no_box : ¬ Box Q := by
  rintro ⟨x,y,z,w,ne,nw,xz,yz,xw,yw⟩
  have p := h.tests
  have r := h.reflection
  have mv := h.motion
  have grid := moves p mv
  obtain ⟨o,ho⟩ := p.origin
  have sums := p.point_sum mv
  obtain ⟨d,add⟩ := sums.onto x y
  obtain ⟨g,rd⟩ := h.directions d
  have nd : ¬ Origin Q (g.send d) := fun o' => h.displacement ne add ((g.origin _).mpr o')
  have hz := (g.origin _).mp ho
  have vert (k : X) (xk : Q x k) (yk : Q y k) :
      ∃ b, Grid Q e f (g.send o) b (g.send k) := by
    have nk : ¬ Origin Q k := fun ok => ok x (h.symmetric x k xk)
    have same := sums.back nk add (sums.zero ho x).2 (p.chord yk xk)
    obtain ⟨a,b,gk⟩ := p.cover (g.send k)
    have ha := h.vertical_of_zero rd nd hz gk ((g.same _ _ _).mp same)
    have eq := p.strip a (g.send o) (g.send o) hz
      (show Grid Q e f a (g.send o) (g.send o) from
        ⟨zero_axis ha,zero_axis hz,fun t _ => iff_of_false (hz t) (ha t),
         (p.axis hz (zero_axis hz)).2.2.2⟩)
    exact ⟨b,eq.symm ▸ gk⟩
  obtain ⟨_,gz⟩ := vert z xz yz
  obtain ⟨_,gw⟩ := vert w xw yw
  obtain ⟨_,_,gx⟩ := p.cover (g.send x)
  have eq := grid.radial_neighbor r (grid.full_rays r p.projection) gx.2.1 gz.2.1 gw.2.1
    ((p.test mv hz gx gz).mp ((g.respects _ _).mp xz))
    ((p.test mv hz gx gw).mp ((g.respects _ _).mp xw))
  exact nw (g.inj (h.separate (p.labels (eq ▸ gz) gw).1))

theorem panel : ReciprocalPanel Q e f i :=
  ⟨⟨h.no_box,moves h.tests h.motion,h.reflection,h.tests.projection⟩,fun _ hit => h.symmetric _ _ hit⟩
end Directed

theorem directed_iff : Directed Q e f i ↔ ReciprocalPanel Q e f i ∧ Directions Q e :=
  ⟨fun h => ⟨h.panel,h.directions⟩,fun ⟨h,d⟩ => ⟨h.incidence,h.movements,h.reflection,d⟩⟩

theorem completion_iff :
    Directed Q e f i ∧ Limits Q e f i ↔ Three Q e f i ∧ Directions Q e :=
  ⟨fun ⟨h,l⟩ => ⟨joint_iff.mpr ⟨h.panel,l⟩,h.directions⟩,
    fun ⟨h,d⟩ => ⟨directed_iff.mpr ⟨panel_of_three h,d⟩,limits h⟩⟩

#print axioms Directed.panel
#print axioms Directed.stable
#print axioms completion_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
