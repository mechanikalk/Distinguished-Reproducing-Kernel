import thermal.ReturnBound
/-! The seed and every step read only the comparison graph K. No order,
clock on the points, enumeration, or growth premise enters the step. -/

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

variable {S T : X → Prop} {n : Nat}

/-- Keep the available points and include every output on old inputs. -/
def Step (K : X → X → X → Prop) (S : X → Prop) (z : X) :=
  S z ∨ ∃ x y, S x ∧ S y ∧ K x y z

def Stage (K : X → X → X → Prop) : Nat → X → Prop :=
  Nat.rec (motive := fun _ => X → Prop) (Origin (Links K)) (fun _ => Step K)

/-- A relationship is available when both inputs and the output have appeared. -/
def Seen (K : X → X → X → Prop) (S : X → Prop) (x y z : X) :=
  S x ∧ S y ∧ S z ∧ K x y z

theorem carries (ag : Agree K L) (sx : S x) (sy : S y) (sz : S z) :
    Seen L (Step L S) x y z ↔ Seen K S x y z :=
  ⟨fun h => ⟨sx,sy,sz,(ag x y z).mpr h.2.2.2⟩,
   fun h => ⟨.inl sx,.inl sy,.inl sz,(ag x y z).mp h.2.2.2⟩⟩

theorem stage_bound (law : Repeat.Law K e f o) (n : Nat) :
    ∃ m, Stage K n m ∧ ∀ x, Stage K n x →
      Mark (Links K) e x ∧ NormBelow (Links K) e f x m := by
  have eq : Equivalent (Links K) (Links K) := fun _ _ => Iff.rfl
  have q := Binary.reflect eq law
  have g := q.1.geometry
  have p := g.spine
  have anc := g.anchor
  have ab : Abelian (Links K) e f := (Binary.select _ q).2.2.1
  have ag := (Binary.unique q).mp ⟨eq,law⟩
  induction n with
  | zero =>
    refine ⟨o,p.origin,?_⟩
    intro x hx
    obtain rfl := p.pin (show Origin (Links K) x from hx)
    exact ⟨Mark.zero p.origin,norm_refl p (zero_axis p.origin)⟩
  | succ n ih =>
    obtain ⟨m,sm,top⟩ := ih
    obtain ⟨w,d,mw,lt,all⟩ := bound p anc ab (top m sm).1
    refine ⟨w,Or.inr ⟨m,m,sm,sm,(ag _ _ _).mpr d⟩,?_⟩
    intro z hz
    change Step K (Stage K n) z at hz
    rcases hz with old|⟨x,y,hx,hy,k⟩
    · exact ⟨(top z old).1,norm_trans p anc (top z old).2 ((norm_test p anc _ _).mp lt.1)⟩
    exact all x y z (top x hx).1 (top y hy).1 (top x hx).2 (top y hy).2 ((ag _ _ _).mp k)

/-- Exact reproduction, agreement on every old triple, and a new
    comparison with a genuinely absent output. The statement applies to
    every returned copy with the same labels, including the shared return. -/
theorem expands (law : Repeat.Law K e f o) (ag : Agree K L) (n : Nat) :
    (∀ x, Stage K (n+1) x ↔ Step L (Stage K n) x) ∧
    (∀ x y z, Stage K n x → Stage K n y → Stage K n z →
      (Seen L (Stage K (n+1)) x y z ↔ Seen K (Stage K n) x y z)) ∧
    ∃ m w, Stage K n m ∧ ¬ Stage K n w ∧ NormLess (Links K) e m w ∧
      Seen L (Stage K (n+1)) m m w ∧ ¬ Seen K (Stage K n) m m w := by
  have eq : Equivalent (Links K) (Links K) := fun _ _ => Iff.rfl
  have q := Binary.reflect eq law
  have p := q.1.geometry.spine
  have anc := q.1.geometry.anchor
  have ab : Abelian (Links K) e f := (Binary.select _ q).2.2.1
  have same := (Binary.unique q).mp ⟨eq,law⟩
  refine ⟨?_,?_,?_⟩
  · intro x
    change Step K (Stage K n) x ↔ _
    constructor
    · rintro (old|⟨u,v,hu,hv,k⟩)
      · exact .inl old
      exact .inr ⟨u,v,hu,hv,(ag _ _ _).mp k⟩
    rintro (old|⟨u,v,hu,hv,k⟩)
    · exact .inl old
    exact .inr ⟨u,v,hu,hv,(ag _ _ _).mpr k⟩
  · intro x y z hx hy hz
    exact ⟨fun h => ⟨hx,hy,hz,(ag _ _ _).mpr h.2.2.2⟩,
           fun h => ⟨Or.inl hx,Or.inl hy,Or.inl hz,(ag _ _ _).mp h.2.2.2⟩⟩
  obtain ⟨m,sm,top⟩ := stage_bound law n
  obtain ⟨w,d,_,lt,_⟩ := bound p anc ab (top m sm).1
  have k := (same _ _ _).mpr d
  have fresh : ¬ Stage K n w := fun sw =>
    lt.2 (norm_antisymm p ((norm_test p anc _ _).mp lt.1) (top w sw).2)
  exact ⟨m,w,sm,fresh,lt,⟨Or.inl sm,Or.inl sm,Or.inr ⟨m,m,sm,sm,k⟩,(ag _ _ _).mp k⟩,
    fun old => fresh old.2.2.1⟩

theorem exact_return (law : Repeat.Law K e f o) (n : Nat) :
    let L := Common.Shared K e
    Agree K L ∧ (∀ x y z, Seen K (Stage K n) x y z → Seen L (Stage K (n+1)) x y z) ∧
    ∃ m w, Stage K n m ∧ ¬ Stage K n w ∧ Seen K (Stage K (n+1)) m m w ∧
      Seen L (Stage K (n+1)) m m w := by
  intro L
  have ag := ((Repeat.criterion K).mp law).2.2
  obtain ⟨_,keep,m,w,sm,fresh,_,new,_⟩ := expands law ag n
  exact ⟨ag,fun x y z h => (keep x y z h.1 h.2.1 h.2.2.1).mpr h,
    m,w,sm,fresh,⟨new.1,new.2.1,new.2.2.1,(ag _ _ _).mpr new.2.2.2⟩,new⟩

#print axioms Step
#print axioms Stage
#print axioms Seen
#print axioms carries
#print axioms stage_bound
#print axioms expands
#print axioms exact_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth
