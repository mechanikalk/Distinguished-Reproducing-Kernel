import BXzLine

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i r u v x y A B E J : X}
variable {C H' : X → Prop}

/-- Pull a closed reading back along multiplication. Row agreement
    removes the choice of a representative for each product. -/
theorem bxz_chain_push (w : rw_marked Q e o f M D P)
    (ch : BXzScale Q e o A B E J r a b c d)
    (old : ∀ x u, am_mul Q e o a x u → (C x ↔ H' u))
    (hx : am_mul Q e o a x u) (hy : am_mul Q e o a y v)
    (xy : BUSpan Q e o A B C x y) : BUSpan Q e o E J H' u v := by
  intro I closed incl seed
  have axis := ad_axis w ch.2.2.2.2.1
  have pull : BUClosed Q e o A B (fun t => ∃ s, am_mul Q e o a t s ∧ I s) := by
    refine ⟨?_,?_,?_⟩
    · rintro t ⟨s,ts,hit⟩
      exact (bxz_live w ch ts).mpr (closed.1 s hit)
    · rintro t l ⟨s,ts,hit⟩ tl
      exact ⟨s,am_move w ts am_refl tl am_refl,hit⟩
    rintro j k l ⟨m,jm,hm⟩ ⟨n,kn,hn⟩ line
    obtain ⟨p,lp,_⟩ := am_total w axis l
    exact ⟨p,lp,closed.2.2 m n p hm hn ((bxz_line w ch jm kn lp).mp line)⟩
  have sub : ∀ t, C t → ∃ s, am_mul Q e o a t s ∧ I s := by
    intro t hit
    obtain ⟨s,ts,_⟩ := am_total w axis t
    exact ⟨s,ts,incl s ((old t s ts).mp hit)⟩
  obtain ⟨s,ys,hit⟩ := xy _ pull sub ⟨u,hx,seed⟩
  exact closed.2.1 s v hit (am_congr w ys hy am_refl am_refl)

/-- The inverse scale tests recovery on the same two positions. -/
theorem bxz_chain_span (w : rw_marked Q e o f M D P)
    (ch : BXzScale Q e o A B E J r a b c d)
    (old : ∀ x u, am_mul Q e o a x u → (C x ↔ H' u))
    (hx : am_mul Q e o a x u) (hy : am_mul Q e o a y v) :
    BUSpan Q e o A B C x y ↔ BUSpan Q e o E J H' u v := by
  obtain ⟨s,l,m,n,p,back,rev,_⟩ := bxz_inverse w ch
  exact ⟨bxz_chain_push w ch old hx hy,
    bxz_chain_push w back (fun t z tz => (old z t ((rev z t).mpr tz)).symm)
      ((rev x u).mp hx) ((rev y v).mp hy)⟩

/-- Every new position still has a strict drop, with failure of
    recovery transported by the reverse implication for spans. -/
theorem bxz_chain_free (w : rw_marked Q e o f M D P)
    (ch : BXzScale Q e o A B E J r a b c d)
    (old : ∀ x u, am_mul Q e o a x u → (C x ↔ H' u))
    (hx : am_mul Q e o a x u) (free : BUFree Q e o A B C x) :
    BUFree Q e o E J H' u := by
  refine ⟨fun hit => free.1 ((old x u hx).mpr hit),?_⟩
  intro v uv miss
  obtain ⟨s,l,m,n,p,back,rev,_⟩ := bxz_inverse w ch
  obtain ⟨y,vy,_⟩ := am_total w (ad_axis w back.2.2.2.2.1) v
  have hy := (rev y v).mpr vy
  obtain ⟨z,yz,fresh,no⟩ := free.2 y ((bxz_chain_span w ch old hx hy).mpr uv)
    (fun hit => miss ((old y v hy).mp hit))
  obtain ⟨t,hz,_⟩ := am_total w (ad_axis w ch.2.2.2.2.1) z
  exact ⟨t,(bxz_chain_span w ch old hy hz).mp yz,fun hit => fresh ((old z t hz).mpr hit),
    fun tv => no ((bxz_chain_span w ch old hz hy).mpr tv)⟩

/-- Keep the same depth throughout and match the entire old family at
    every adjoining. The next family is exactly the corresponding span. -/
theorem bxz_chain_map (w : rw_marked Q e o f M D P)
    (ch : BXzScale Q e o A B E J r a b c d) (path : BUChain Q e o A B i C) :
    ∃ I, BUChain Q e o E J i I ∧ ∀ x u, am_mul Q e o a x u → (C x ↔ I u) := by
  refine path (fun j H => ∃ I, BUChain Q e o E J j I ∧
    ∀ x u, am_mul Q e o a x u → (H x ↔ I u)) ?_ ?_
  · exact fun _ jo => ⟨_,bu_begin jo,fun _ _ _ => ⟨fun hit => hit,fun hit => hit⟩⟩
  rintro j k H x ⟨I,prev,old⟩ jk live free
  obtain ⟨u,hx,_⟩ := am_total w (ad_axis w ch.2.2.2.2.1) x
  exact ⟨_,bu_more prev jk ((bxz_live w ch hx).mp live) (bxz_chain_free w ch old hx free),
    fun _ _ hy => bxz_chain_span w ch old hx hy⟩

theorem bxz_chain (w : rw_marked Q e o f M D P)
    (ch : BXzScale Q e o A B E J r a b c d) :
    BUIndependent Q e o A B i ↔ BUIndependent Q e o E J i := by
  constructor
  · rintro ⟨C,path⟩
    obtain ⟨I,other,_⟩ := bxz_chain_map w ch path
    exact ⟨I,other⟩
  rintro ⟨I,path⟩
  obtain ⟨s,l,m,n,p,back,_,_⟩ := bxz_inverse w ch
  obtain ⟨C,other,_⟩ := bxz_chain_map w back path
  exact ⟨C,other⟩

#print axioms bxz_chain_push
#print axioms bxz_chain_span
#print axioms bxz_chain_free
#print axioms bxz_chain_map
#print axioms bxz_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
