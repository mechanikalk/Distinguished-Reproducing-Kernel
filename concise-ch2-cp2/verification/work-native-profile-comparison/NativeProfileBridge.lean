import NativeProfilePairing

/-! A correspondence can have several representatives of a single row.
It preserves incidence in both directions and covers each side. Choose
the image of a radial witness relative to the fixed image of its pole. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
variable {X Y Z : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {S : Z → Z → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y} {j k m : Z}
variable {t s : GaussianTerm}

structure Bridge (Q : X → X → Prop) (R : Y → Y → Prop) (G : X → Y → Prop) : Prop where
  left : ∀ x, ∃ y, G x y
  right : ∀ y, ∃ x, G x y
  edge : ∀ {x y p q}, G x p → G y q → (Q x y ↔ R p q)

def Reverse (G : X → Y → Prop) (y : Y) (x : X) := G x y

def Axial (Q : X → X → Prop) (e : X) (R : Y → Y → Prop) (a : Y)
    (G : X → Y → Prop) (x : X) (p : Y) := G x p ∧ Radial Q e x ∧ Radial R a p

variable {G : X → Y → Prop}

theorem Axial.flip (d : Axial Q e R a G x p) : Axial R a Q e (Reverse G) p x :=
  ⟨d.1,d.2.2,d.2.1⟩

theorem Bridge.flip (d : Bridge Q R G) : Bridge R Q (Reverse G) :=
  ⟨d.right,d.left,fun u v => (d.edge u v).symm⟩

theorem Bridge.origin (d : Bridge Q R G) (g : G x p) : Origin Q x ↔ Origin R p := by
  constructor
  · intro hx q hit
    obtain ⟨y,v⟩ := d.right q
    exact hx _ ((d.edge g v).mpr hit)
  · intro hp y hit
    obtain ⟨q,v⟩ := d.left y
    exact hp _ ((d.edge g v).mp hit)

theorem Bridge.ray (d : Bridge Q R G) (ge : G e a) (rx : Radial Q e x) :
    ∃ p, Axial Q e R a G x p := by
  rcases rx with rfl|no
  · exact ⟨a,ge,.inl rfl,.inl rfl⟩
  obtain ⟨p,gp⟩ := d.left x
  refine ⟨p,gp,.inr no,.inr ?_⟩
  rintro ⟨q,aq,pq⟩
  obtain ⟨y,gy⟩ := d.right q
  exact no ⟨y,(d.edge ge gy).mpr aq,(d.edge gp gy).mpr pq⟩

theorem Bridge.same_row (d : Bridge Q R G) (gp : G x p) (gq : G x q) : SameRow R p q := by
  intro r
  obtain ⟨y,gy⟩ := d.right r
  exact (d.edge gp gy).symm.trans (d.edge gq gy)

theorem Bridge.single (d : Bridge Q R G) (k : Three R a b c)
    (gp : Axial Q e R a G x p) (gq : Axial Q e R a G x q) : p=q :=
  (k.ground.2.moves.radial_extensionality k.ground.2.reflection p q gp.2.2 gq.2.2
    (d.same_row gp.1 gq.1)).1

#print axioms Bridge.ray
#print axioms Bridge.single
end Concise.NativeIncidenceDiagram.LocalBook.Profile
