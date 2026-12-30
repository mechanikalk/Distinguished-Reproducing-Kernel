import OPViaFactors

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- At any chosen shift, a composite norm supplies both paths through
    the same divisor. Keeping repeated steps covers a prime square too. -/
theorem op_via_split (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (rt : Aligned Q e t) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (xi : IntrinsicSum Q x i z) :
    CountPrime Q e o b ∨
      ∃ g h u y j v k, Divides Q e o i u z ∧ am_mul Q e o g h u ∧
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) t g u y j ∧
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) t h u v k := by
  rcases op_dichotomy w hi hx nx xx ae xi with prime|⟨p,q,_,_,hp,_,hq,ne,pq,_⟩
  · exact .inl prime
  have nb := roc_live w (count_mul w hx hx xx) ae
  have nq := fun qo => nb ((am_zero w pq).mpr (.inr qo))
  obtain ⟨r,hr,s,hs,rs⟩ := count_prime_factor w hq nq ne
  obtain ⟨m,_,pr⟩ := cd_mul w hp.1 hr.1
  obtain ⟨g,h,u,hg,hh,gp,hr',gh,uz⟩ :=
    (op_pair w hi hx xx ae xi hp.1 hr.1 pr).mp ⟨s,hs,am_compose w pr rs pq⟩
  obtain ⟨_,_,_,_,⟨y,j,left⟩,⟨v,k,right⟩,_⟩ :=
    op_row_diamond w hi rt (count_prime_norm w hi hp hg gp) (count_prime_norm w hi hr hh hr') gp hr' gh
  exact .inr ⟨g,h,u,y,j,v,k,uz,gh,left,right⟩

theorem op_via_test (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (rt : Aligned Q e t) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (xi : IntrinsicSum Q x i z) :
    CountPrime Q e o b ↔
      ∀ g u y j, Divides Q e o i u z →
        ¬ Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) t g u y j := by
  constructor
  · exact fun prime _ _ _ _ uz path =>
      op_via_obstruction w hi path uz ((op_line w hi hx xx ae xi).2.2.mp prime)
  intro miss
  rcases op_via_split w hi rt hx nx xx ae xi with prime|⟨g,_,u,y,j,_,_,uz,_,path,_⟩
  · exact prime
  exact (miss g u y j uz path).elim

/-- The bound stays fixed. The path test needs neither a proposed
    prime nor a product witness, and any one aligned shift suffices. -/
theorem op_via_far (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (rt : Aligned Q e t) :
    (∀ m, rc_count Q e o m → ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountPrime Q e o b) ↔
    (∀ m, rc_count Q e o m → ∃ x z, rc_count Q e o x ∧ Smaller Q e o m x ∧
      IntrinsicSum Q x i z ∧ ∀ g u y j, Divides Q e o i u z →
        ¬ Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) t g u y j) := by
  have plus := (an_group w).reversible.toProbeSum.total
  constructor
  · intro counts m hm
    obtain ⟨x,a,b,hx,mx,xx,ae,prime⟩ := counts m hm
    obtain ⟨z,xi⟩ := plus x i
    exact ⟨x,z,hx,mx,xi,fun _ _ _ _ uz path =>
      op_via_obstruction w hi path uz ((op_line w hi hx xx ae xi).2.2.mp prime)⟩
  intro paths m hm
  obtain ⟨x,z,hx,mx,xi,miss⟩ := paths m hm
  obtain ⟨a,_,xx⟩ := cd_mul w hx hx
  obtain ⟨b,ae⟩ := plus a e
  have nx : ¬ SameRow Q x o := by
    intro xo
    exact read_no_back w mx ⟨m,hm,(ag_rows w (am_rev xo) am_refl am_refl).mp
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) m).1⟩
  exact ⟨x,a,b,hx,mx,xx,ae,(op_via_test w hi rt hx nx xx ae xi).mpr miss⟩

#print axioms op_via_split
#print axioms op_via_test
#print axioms op_via_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
