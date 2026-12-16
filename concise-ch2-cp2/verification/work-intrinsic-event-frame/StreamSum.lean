import StreamBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionLimit
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance
variable {r s f g j l₁ l₂ : Nat → F}

theorem bound_quotient (ht : Cone t) (nt : t≠𝟘) (ha : Cone a) (na : a≠𝟘) :
    ∃ u : F, Cone u ∧ u≠𝟘 ∧ a*u=t := by
  have eq : a*(Fld.inv a*t)=t := by rw [←mulA,mulI na,one_mul]
  exact ⟨_,cone_prod (cone_inv ha (mulI na)) ht,
    fun zero => nt (eq.symm.trans (by rw [zero,mul_zero])),eq⟩

theorem split_tolerance (ht : Cone t) (nt : t≠𝟘) :
    ∃ u : F, Cone u ∧ u≠𝟘 ∧ two*(u+u)=t := by
  obtain ⟨u,hu,nu,eq⟩ := bound_quotient ht nt (cone_prod cone_two cone_two)
    (mul_ne two_ne two_ne)
  exact ⟨u,hu,nu,(show two*(u+u)=two*two*u by fring [two]).trans eq⟩

/-- The surplus in the norm estimate is the norm of the difference
    plus twice the two original surpluses. -/
theorem sum_slack (ha : Cone (u + -(a*a†))) (hb : Cone (v + -(b*b†))) :
    Cone (two*(u+v) + -((a+b)*(a+b)†)) := by
  rw [show two*(u+v) + -((a+b)*(a+b)†) =
    two*((u + -(a*a†))+(v + -(b*b†))) + (a + -b)*(a + -b)† by fring [two]]
  exact cone_join (cone_prod cone_two (cone_join ha hb)) ⟨_,rfl⟩

theorem add_separations (h : NearSq a b u) (k : NearSq c d u)
    (delta : x + -y = a + -b + (c + -d)) (eq : two*(u+u)=t) :
    NearSq x y t := by
  unfold NearSq
  rw [delta,←eq]
  exact sum_slack (a:=a + -b) (b:=c + -d) h k

theorem tail_chain (h : JointTail f g) (k : JointTail g r) : JointTail f r := by
  intro t ht nt
  obtain ⟨a,ha,na,eq⟩ := split_tolerance ht nt
  obtain ⟨m,H⟩ := h a ha na
  obtain ⟨n,K⟩ := k a ha na
  have i := Nat.le_add_right m n
  have j := Nat.le_add_left n m
  refine ⟨m+n,?_⟩
  intro p q hp hq
  exact add_separations (H p (m+n) (Nat.le_trans i hp) i)
    (K (m+n) q j (Nat.le_trans j hq)) (by fring) eq

theorem tail_add (h : JointTail f g) (k : JointTail r s) :
    JointTail (fun n => f n + r n) (fun n => g n + s n) := by
  intro t ht nt
  obtain ⟨a,ha,na,eq⟩ := split_tolerance ht nt
  obtain ⟨m,H⟩ := h a ha na
  obtain ⟨n,K⟩ := k a ha na
  have i := Nat.le_add_right m n
  have j := Nat.le_add_left n m
  refine ⟨m+n,?_⟩
  intro p q hp hq
  change NearSq (f p + r p) (g q + s q) t
  exact add_separations (H p q (Nat.le_trans i hp) (Nat.le_trans i hq))
    (K p q (Nat.le_trans j hp) (Nat.le_trans j hq)) (by fring) eq

theorem tail_neg (h : JointTail f g) :
    JointTail (fun n => -(f n)) (fun n => -(g n)) := by
  intro t ht nt
  obtain ⟨m,H⟩ := h t ht nt
  refine ⟨m,?_⟩
  intro i j hi hj
  change NearSq (-(f i)) (-(g j)) t
  unfold NearSq
  rw [show -(f i) + -(-(g j)) = g j + -(f i) by fring]
  exact near_swap (H i j hi hj)

theorem tail_star (h : JointTail f g) :
    JointTail (fun n => (f n)†) (fun n => (g n)†) := by
  intro t ht nt
  obtain ⟨m,H⟩ := h t ht nt
  refine ⟨m,?_⟩
  intro i j hi hj
  change NearSq (f i)† (g j)† t
  unfold NearSq
  rw [show ((f i)† + -(g j)†)*((f i)† + -(g j)†)† =
    (f i + -(g j))*(f i + -(g j))† by fring]
  exact H i j hi hj

#print axioms bound_quotient
#print axioms split_tolerance
#print axioms sum_slack
#print axioms add_separations
#print axioms tail_chain
#print axioms tail_add
#print axioms tail_neg
#print axioms tail_star
end Concise.FieldModel.SectionLimit
