import CentreBase

/-! The image of the first mark determines a parallel motion fixing the
origin up to rows. This detects half-turns and classifies involutions. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
variable {X : Type} {Q D : X → X → Prop} {e f o x y : X}

private theorem parallel_turn (p : Spine Q e f o) (d : Generation.Parallel Q D)
    (fix : D o o) (de : D e x) (h : HalfTurn Q e x) : Turn Q D := by
  let N := fun a b => IntrinsicSum Q a b o
  have n : Turn Q N := negative_turn p
  obtain ⟨_,hz,nz⟩ := n.2.1
  have rows : SameAction Q D N :=
    fun da na => parallel_rows p d n.1 fix (p.pin hz ▸ nz) de ((half_iff p _ _).mp h) da na
  refine ⟨d,⟨o,p.origin,fix⟩,?_,?_⟩
  · intro a b c ab bc z
    have aa : Chain N N a a := (negate_square p a a).mpr (fun _ => Iff.rfl)
    exact (rows.chain (N:=D) (S:=N) rows (negate_bridge p) ⟨b,ab,bc⟩ aa z).symm
  · intro stay
    apply n.2.2.2
    intro a b nb z
    obtain ⟨c,dc⟩ := d.total a
    exact (stay a c dc z).trans (rows dc nb z)

theorem parallel_twice (p : Spine Q e f o) (d : Generation.Parallel Q D)
    (fix : D o o) (de : D e x) (dx : D x y) (h : HalfTurn Q e y)
    {a b c : X} (ab : D a b) (bc : D b c) : HalfTurn Q a c :=
  ⟨Chain D D,parallel_turn p (chain_parallel d d) ⟨o,fix,fix⟩ ⟨x,de,dx⟩ h,b,ab,bc⟩

theorem parallel_involution (p : Spine Q e f o) (d : Generation.Parallel Q D)
    (fix : D o o) (iv : ∀ {x y z}, D x y → D y z → SameRow Q z x) :
    (∀ {x y}, D x y → SameRow Q x y) ∨ (∀ {x y}, D x y → HalfTurn Q x y) := by
  obtain ⟨x,de⟩ := d.total e
  obtain ⟨y,dx⟩ := d.total x
  have prod := p.parallel_product d fix de (p.parallel_axis d fix (.inl rfl) de) dx
  have ye : y=e := p.axis (.inl rfl) (iv de dx)
  subst y
  rcases square_choices p prod with h|h
  · subst x
    exact .inl (fun v => parallel_rows p (unchanged Q) d rfl fix rfl de rfl v)
  · exact .inr (fun v => ⟨D,parallel_turn p d fix de h,v⟩)

#print axioms parallel_turn
#print axioms parallel_twice
#print axioms parallel_involution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
