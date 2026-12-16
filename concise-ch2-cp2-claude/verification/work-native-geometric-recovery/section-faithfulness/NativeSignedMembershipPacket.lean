import NativeJointSignedHistory

/-! Scalar registers are genuine singleton rows at the fixed origin. Adding
registers to any generated admitted source commutes with the unique native
successor, including its action on every original source section. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeSignedMembership
open NativeCompletedPointGeometry (Scalar Point origin pairing)
open NativeJointSigned
variable {I J : Type} {face : Bool}

def scalarSection (face : Bool) (a : Scalar) : Point → Scalar :=
  rows face [(a,origin)]

def naturalSection (face : Bool) (n : Nat) := scalarSection face (n : Scalar)

theorem read_scalar (face : Bool) (a : Scalar) : scalarSection face a origin=a := by
  change a*canonical face origin origin+0=a
  rw [kernel_origin]
  grind

theorem scalar_injective {a b : Scalar} (h : scalarSection face a=scalarSection face b) : a=b := by
  have he := congrFun h origin
  rw [read_scalar,read_scalar] at he
  exact he

theorem natural_injective {m n : Nat} (h : naturalSection face m=naturalSection face n) : m=n := by
  have hc : (m : Scalar)=(n : Scalar) := scalar_injective h
  have he := NativeCauchyScalars.embed_injective hc
  exact Rat.natCast_inj.mp (congrArg NativeGaussianRational.Scalar.re he)

theorem action_origin (s : Input face I) : action s origin=origin := by
  unfold action
  rw [NativeSelection.act_formula]
  apply Prod.ext <;> simp only [pairing,origin] <;> grind only

def withCells (s : Input face I) (r : J → Scalar) : Input face (I ⊕ J) :=
  ⟨(s.val.1,phase s,direction s,Sum.elim (content s) (fun j => scalarSection face (r j))),
    by
      intro i
      cases i with
      | inl k => exact s.property.1 k
      | inr j => exact ⟨[(r j,origin)],rfl⟩,
    s.property.2⟩

def sourceView (s : Input face (I ⊕ J)) : Input face I :=
  ⟨(s.val.1,phase s,direction s,fun i => content s (.inl i)),
    fun i => s.property.1 (.inl i), s.property.2⟩

theorem source_cells (s : Input face I) (r : J → Scalar) : sourceView (withCells s r)=s := rfl

theorem content_cells (s : Input face I) (r : J → Scalar) (i : I ⊕ J) :
    content (successor (withCells s r)) i=content (withCells (successor s) r) i := by
  cases i with
  | inl k =>
    obtain ⟨rs,hr⟩ := s.property.1 k
    exact (content_next (withCells s r) (.inl k) rs hr).trans (content_next s k rs hr).symm
  | inr j =>
    refine (content_next (withCells s r) (.inr j) [(r j,origin)] rfl).trans ?_
    rw [List.map_cons,List.map_nil,move,action_origin]
    rfl

theorem successor_cells (s : Input face I) (r : J → Scalar) :
    successor (withCells s r)=withCells (successor s) r := by
  apply Subtype.ext
  refine Prod.ext ((successor (withCells s r)).property.2.1.trans
    (successor s).property.2.1.symm) (Prod.ext ?_ (Prod.ext ?_ (funext (content_cells s r))))
  · exact (phase_next (withCells s r)).trans (phase_next s).symm
  · exact (direction_next (withCells s r)).trans (direction_next s).symm

theorem orbit_cells (s : Input face I) (r : J → Scalar) (n : Nat) :
    orbit (withCells s r) n=withCells (orbit s n) r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit,ih,successor_cells,orbit]

def registers (ρ : Nat → Scalar) (q n : Nat) : Nat → Scalar
  | 0 => (n : Scalar)
  | 1 => (q : Scalar)
  | j+2 => ρ j

def packet (s : Input face I) (ρ : Nat → Scalar) (q n : Nat) : Input face (I ⊕ Nat) :=
  withCells s (registers ρ q n)

theorem packet_orbit (s : Input face I) (ρ : Nat → Scalar) (q n t : Nat) :
    orbit (packet s ρ q n) t=packet (orbit s t) ρ q n := orbit_cells s _ t

theorem packet_readout (s : Input face I) (ρ : Nat → Scalar) (q n t : Nat) :
    let a := orbit (packet s ρ q n) t
    sourceView a=orbit s t ∧
    (∀ i, content a (.inl i)=content (orbit s t) i) ∧
    content a (.inr 0)=naturalSection face n ∧
    content a (.inr 1)=naturalSection face q ∧
    (∀ j, content a (.inr (j+2))=scalarSection face (ρ j)) := by
  dsimp only
  rw [packet_orbit]
  exact ⟨rfl,fun _ => rfl,rfl,rfl,fun _ => rfl⟩

end Concise.NativeSignedMembership
