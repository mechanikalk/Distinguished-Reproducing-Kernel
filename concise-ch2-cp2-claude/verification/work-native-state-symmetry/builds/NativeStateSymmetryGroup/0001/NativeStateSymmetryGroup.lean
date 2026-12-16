import NativeStateSymmetryAlignment

/-! Bridges compose as relations. Reversing one recovers the original
row. Separated rows give exact recovery of the point as well. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q P U D M N S : X → X → Prop}
variable {K L A : X → X → X → Prop} {x y z u v : X}

def SeparatedRows (Q : X → X → Prop) := ∀ {x y}, SameRow Q x y → x=y

theorem rigid_bridge (h : SeparatedRows Q) (k : SeparatedRows P) (d : Bridge Q P D) :
    RigidMap D :=
  ⟨fun a b => k (d.same_row a b),fun a b => h (d.flip.same_row a b)⟩

def Chain (D M : X → X → Prop) (x z : X) := ∃ y, D x y ∧ M y z

theorem chain_assoc : Chain (Chain D M) N x z ↔ Chain D (Chain M N) x z :=
  ⟨fun ⟨_,⟨_,h,k⟩,l⟩ => ⟨_,h,_,k,l⟩,fun ⟨_,h,_,k,l⟩ => ⟨_,⟨_,h,k⟩,l⟩⟩

theorem chain_left : Chain Eq D x z ↔ D x z :=
  ⟨fun ⟨_,l,h⟩ => l.symm ▸ h,fun h => ⟨_,rfl,h⟩⟩

theorem chain_right : Chain D Eq x z ↔ D x z :=
  ⟨fun ⟨_,h,r⟩ => r ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem chain_reverse : Reverse (Chain D M) x z ↔ Chain (Reverse M) (Reverse D) x z :=
  ⟨fun ⟨_,h,k⟩ => ⟨_,k,h⟩,fun ⟨_,k,h⟩ => ⟨_,h,k⟩⟩

theorem bridge_identity (Q : X → X → Prop) : Bridge Q Q Eq :=
  ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩

theorem bridge_chain (d : Bridge Q P D) (m : Bridge P U M) : Bridge Q U (Chain D M) :=
  compose_bridge d m

theorem corresponds_identity (K : X → X → X → Prop) : Corresponds Eq K K :=
  ⟨⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩,by rintro _ _ _ _ _ _ rfl rfl rfl; exact Iff.rfl⟩

theorem Corresponds.chain (d : Corresponds D K L) (m : Corresponds M L A) :
    Corresponds (Chain D M) K A := by
  have c := bridge_chain d.edges m.edges
  refine ⟨⟨c.left,c.right⟩,?_⟩
  rintro _ _ _ _ _ _ ⟨_,a,b⟩ ⟨_,g,h⟩ ⟨_,l,r⟩
  exact (d.2 a g l).trans (m.2 b h r)

theorem return_rows (d : Bridge Q P D) :
    (∀ x, Chain D (Reverse D) x x) ∧ (∀ {x y}, Chain D (Reverse D) x y → SameRow Q x y) :=
  ⟨fun x => (d.left x).imp fun _ h => ⟨h,h⟩,fun ⟨_,a,b⟩ => d.flip.same_row a b⟩

theorem chain_inverse (d : Bridge Q P D) (h : SeparatedRows Q) :
    Chain D (Reverse D) x y ↔ x=y :=
  ⟨fun c => h ((return_rows d).2 c),fun eq => eq ▸ (return_rows d).1 x⟩

theorem rigid_iff (d : Bridge Q P D) : RigidMap D ↔
    (∀ x y, Chain D (Reverse D) x y ↔ x=y) ∧
    (∀ x y, Chain (Reverse D) D x y ↔ x=y) := by
  constructor
  · intro r
    exact ⟨fun x _ => ⟨fun ⟨_,a,b⟩ => r.2 a b,fun h => h ▸ (return_rows d).1 x⟩,
      fun x _ => ⟨fun ⟨_,a,b⟩ => r.1 a b,fun h => h ▸ (return_rows d.flip).1 x⟩⟩
  · exact fun h => ⟨fun a b => (h.2 _ _).mp ⟨_,a,b⟩,fun a b => (h.1 _ _).mp ⟨_,a,b⟩⟩

/-- Compare the target rows of the images of each source point. -/
def SameAction (P D M : X → X → Prop) :=
  ∀ {x y z}, D x y → M x z → SameRow P y z

theorem action_refl (d : Bridge Q P D) : SameAction P D D :=
  fun a b => d.same_row a b

theorem SameAction.symm (h : SameAction P D M) : SameAction P M D :=
  fun a b t => (h b a t).symm

theorem SameAction.trans (h : SameAction P D M) (k : SameAction P M N) (m : Bridge Q P M) :
    SameAction P D N := by
  intro x y z a b t
  obtain ⟨_,w⟩ := m.left x
  exact (h a w t).trans (k w b t)

theorem SameAction.swap (h : SameAction P D M) (m : Bridge Q P M) :
    SameAction Q (Reverse D) (Reverse M) := by
  intro x y z a b t
  obtain ⟨_,w⟩ := m.left y
  obtain ⟨r,l⟩ := m.left t
  exact (m.edge w l).trans ((h a w r).symm.trans (m.edge b l).symm)

theorem SameAction.chain (h : SameAction P D M) (k : SameAction U N S) (s : Bridge P U S) :
    SameAction U (Chain D N) (Chain M S) := by
  rintro _ _ _ ⟨x,a,b⟩ ⟨_,c,g⟩ t
  obtain ⟨_,w⟩ := s.left x
  obtain ⟨r,l⟩ := s.right t
  exact (k b w t).trans ((s.edge w l).symm.trans ((h a c r).trans (s.edge g l)))

theorem action_inverse (d : Bridge Q P D) :
    SameAction Q (Chain D (Reverse D)) Eq ∧ SameAction P (Chain (Reverse D) D) Eq := by
  constructor
  · rintro _ _ _ a rfl t
    exact ((return_rows d).2 a t).symm
  · rintro _ _ _ a rfl t
    exact ((return_rows d.flip).2 a t).symm

theorem Corresponds.inverse (c : Corresponds D K L) :
    Corresponds (Chain D (Reverse D)) K K ∧ Corresponds (Chain (Reverse D) D) L L ∧
    SameAction (KernelEdges K) (Chain D (Reverse D)) Eq ∧
    SameAction (KernelEdges L) (Chain (Reverse D) D) Eq :=
  ⟨c.chain c.swap,c.swap.chain c,action_inverse c.edges⟩

#print axioms SeparatedRows
#print axioms rigid_bridge
#print axioms Chain
#print axioms chain_assoc
#print axioms chain_left
#print axioms chain_right
#print axioms chain_reverse
#print axioms bridge_identity
#print axioms bridge_chain
#print axioms corresponds_identity
#print axioms Corresponds.chain
#print axioms return_rows
#print axioms chain_inverse
#print axioms rigid_iff
#print axioms SameAction
#print axioms action_refl
#print axioms SameAction.symm
#print axioms SameAction.trans
#print axioms SameAction.swap
#print axioms SameAction.chain
#print axioms action_inverse
#print axioms Corresponds.inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
