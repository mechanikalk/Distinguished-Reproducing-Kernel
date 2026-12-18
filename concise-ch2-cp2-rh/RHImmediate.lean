import RHImages

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {A B C E H : X → X → Prop} {S T : X → Prop}

def StrictPart (S T : X → Prop) : Prop := Inside S T ∧ ¬ Inside T S

/-- One proper inclusion, with no strictly intermediate paired image of
    the same original set. No arithmetic or distinguished point is used. -/
def ImmediateImage (Q : X → X → Prop) (S T : X → Prop) : Prop :=
  (∃ A B, pmv_pair Q A B ∧ Inside T (Moved S A) ∧ Inside (Moved S A) T) ∧
  StrictPart T S ∧
  ¬ ∃ C E, pmv_pair Q C E ∧ StrictPart T (Moved S C) ∧ StrictPart (Moved S C) S

theorem unit_cases (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (ha : Gaussian Q e o i a) : LatticeUnit Q e o i a ∨ ¬ LatticeUnit Q e o i a := by
  obtain ⟨n,an',_⟩ := gaussian_norm w hi ha
  rcases hs_row_cases w n e with ne|ne
  · obtain ⟨b,ab,prod⟩ := an'
    exact .inl ((unit_iff_norm w hi ha).mpr ⟨b,ab,am_move w prod am_refl am_refl ne⟩)
  exact .inr (fun u => ne (norm_unique w an' (unit_norm w hi u)))

/-- A nontrivial factorization supplies the forbidden intermediate image.
    Conversely every such image supplies a nontrivial factorization. -/
theorem image_prime (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z)
    (pair : pmv_pair Q A B) (ea : A e q) (out : ∀ z, T z ↔ Moved S A z) :
    ImmediateImage Q S T ↔ PrimeEquation Q e o i q := by
  have toA : Inside T (Moved S A) := fun {z} => (out z).mp
  have toT : Inside (Moved S A) T := fun {z} => (out z).mpr
  have nq := mark_live w pair ea
  have inside := image_inside w hi eq pair ea
  have full := image_full w pin hi eq pair ea
  apply Iff.trans _ (prime_iff_atom w hi).symm
  constructor
  · rintro ⟨_,⟨sub,proper⟩,gap⟩
    have hq := (eq q).mp (inside.mp (fun {_} h => sub (toT h)))
    refine ⟨hq,nq,fun unit => proper (fun {_} h => toT ((full.mpr unit).2 h)),?_⟩
    intro x y hx hy xy
    rcases unit_cases w hi hx with ux|nx
    · exact .inl ux
    rcases unit_cases w hi hy with uy|ny
    · exact .inr uy
    have live : ¬ SameRow Q x o := fun xo => nq ((am_zero w xy).mpr (.inl xo))
    obtain ⟨C,E,p,ex⟩ := (ra_axis w (gaussian_axis w hx)).resolve_left live
    have pc := pmv_of p
    have ac := (image_order w pin hi eq pair ea pc ex).mpr ⟨y,hy,xy⟩
    have cs := (image_inside w hi eq pc ex).mpr ((eq x).mpr hx)
    apply False.elim
    apply gap
    refine ⟨C,E,pc,⟨fun {_} h => ac (toA h),?_⟩,cs,?_⟩
    · intro ct
      exact ny ((reverse_factor w live hy xy).mp
        ((image_order w pin hi eq pc ex pair ea).mp (fun {_} h => toA (ct h))))
    exact fun sc => nx ((image_full w pin hi eq pc ex).mp ⟨cs,sc⟩)
  intro atom
  have sub := inside.mpr ((eq q).mpr atom.1)
  refine ⟨⟨A,B,pair,toA,toT⟩,⟨fun {_} h => sub (toA h),?_⟩,?_⟩
  · exact fun st => atom.2.2.1 (full.mp ⟨sub,fun {_} h => toA (st h)⟩)
  rintro ⟨C,E,pc,⟨tc,nct⟩,cs,nsc⟩
  obtain ⟨x,ex⟩ := pc.1.1 e
  have hx := (eq x).mp ((image_inside w hi eq pc ex).mp cs)
  obtain ⟨y,hy,xy⟩ := (image_order w pin hi eq pair ea pc ex).mp (fun {_} h => tc (toT h))
  rcases atom.2.2.2 x y hx hy xy with ux|uy
  · exact nsc ((image_full w pin hi eq pc ex).mpr ux).2
  have ca := (image_order w pin hi eq pc ex pair ea).mpr
    ((reverse_factor w (mark_live w pc ex) hy xy).mpr uy)
  exact nct (fun {_} h => toT (ca h))

theorem prime_motion (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z) :
    (∃ A B, pmv_pair Q A B ∧ A e q ∧ ImmediateImage Q S (Moved S A)) ↔
      PrimeEquation Q e o i q := by
  constructor
  · rintro ⟨A,B,p,ea,cover⟩
    exact (image_prime w pin hi eq p ea (fun _ => Iff.rfl)).mp cover
  intro h
  obtain ⟨A,B,p,ea⟩ := (ra_axis w (gaussian_axis w h.1)).resolve_left h.2.1
  exact ⟨A,B,pmv_of p,ea,(image_prime w pin hi eq (pmv_of p) ea (fun _ => Iff.rfl)).mpr h⟩

#print axioms unit_cases
#print axioms image_prime
#print axioms prime_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
