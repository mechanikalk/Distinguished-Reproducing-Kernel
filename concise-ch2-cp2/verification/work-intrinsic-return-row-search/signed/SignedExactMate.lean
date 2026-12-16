import SignedExactInverse

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidencePlane (Origin Radial Same)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q : X → X → Prop}
variable {e o c d x y z u v a b : X} {K L : X → X → X → Prop}

variable {k r s t i j w : X}

/-- Two points touching the same probe agree on every comparison
    along that radius. A second such comparison would give the
    two directions a common contact. -/
theorem hs_exact_radial (sym : ∀ a b, Q a b → Q b a)
    (h : Q x k) (g : Q y k) : Same Q k x y := by
  rintro t (rfl|none)
  · exact ⟨fun _ => g,fun _ => h⟩
  exact ⟨fun hit => (none ⟨x,sym _ _ h,sym _ _ hit⟩).elim,
         fun hit => (none ⟨y,sym _ _ g,sym _ _ hit⟩).elim⟩

/-- The sum predicate already allows the opposite order. This
    uses the witnessing relation with its arguments exchanged. -/
theorem hs_exact_swap (p : ProbeSum Q K) :
    ProbeSum Q (fun a b d => K b a d) :=
  ⟨fun a b => p.total b a,fun h t => ⟨(p.zero h t).2,(p.zero h t).1⟩,
    fun h a b r s => p.compatible h b a r s⟩

/-- In a calibrated table a returned zero from the opposite face
    forces the sum witness to end at a blank index. Constant rows
    themselves need not have been assumed unique or blank. -/
theorem hs_exact_mate_zero (F : X → X → X)
    (left : ∀ y, F o y = e) (right : ∀ x, F x o = e)
    (many : ¬ ∀ t, t = e)
    (scale : ∀ i j z, hs_rescale (Links (fun x y t => F x y = t)) e o e
      (fun x y t => F x y = t) i j z ↔ F i j = z)
    (off : ¬ ∀ t, Aligned (Links (fun x y z => F x y = z)) e t)
    (hit : hs_mate (fun x y t => F x y = t) x r o) :
    let K := fun a b d => F a b = d
    ∃ j v T, ConstantRow K j e ∧ Origin (Links K) j ∧ ProbeSum (Links K) T ∧ T x v j ∧
      ∃ b, K v r b ∧ ac_recip (Links K) e j b o := by
  intro K
  obtain ⟨_,_,zero,_,_⟩ := hs_exact_directions F F left right many (left o) scale
  obtain ⟨i,j,v,t,row,⟨T,p,h⟩,val,inv⟩ := hit
  have ie : i = e := (row o).symm.trans (right j)
  subst i
  refine ⟨j,v,T,row,?_,p,h,t,val,inv⟩
  rcases inv with ⟨_,oj⟩|⟨_,ej⟩|⟨H,J,m,_,oe⟩
  · exact fun a edge => zero a ((oj a).mpr edge)
  · have eq : e = j := (left o).symm.trans (hs_exact_closed (K := K) scale (x := o) (y := o) (left o) ej)
    have bad := hs_exact_index F left right many scale
    exact (bad e (eq.symm ▸ row)).elim
  apply False.elim
  apply off
  intro a
  have al : Aligned (Links K) a o :=
    ⟨o,.inr (fun ⟨b,_,ob⟩ => zero b ob),fun _ => Iff.rfl⟩
  exact hs_exact_flip ((m.1.2.2 oe a).mp al)

/-- Simultaneous restrictions on the two tables. The primary
    graph distinguishes two points at t but they agree along k.
    If the mate returns zero at x and separates zero from the
    unit in column t, the sum witness constructs a live point
    perpendicular to k in the project's radial sense. -/
theorem hs_exact_transverse (F G : X → X → X) (o c : X)
    (left : ∀ y, F o y = F o o) (right : ∀ x, F x o = F o o)
    (many : ¬ ∀ t, t = F o o) (next : G o o = F o o)
    (agree : ∀ i j z, hs_scale_table (Links (fun x y t => F x y = t)) (F o o) o c
      (fun x y t => F x y = t) i j z ↔ G i j = z) :
    let K := fun a b d => F a b = d
    let Q := Links K
    let e := F o o
    ∀ k x y t r, (¬ Origin Q k) → Same Q k x y →
      F x t = o → F y t = e → hs_mate K x r o →
      (∀ v, hs_mate K v t o → hs_mate K v t e → False) →
      ∃ w, ¬ Origin Q w ∧ sx_quiet Q k w := by
  intro K Q e k x y t r live along xo ye hit separate
  obtain ⟨_,_,whole,law,zero,_,off,rows,_⟩ := hs_exact_whole F G o c left right many next agree
  obtain ⟨j,v,T,row,blank,p,h,_⟩ :=
    hs_exact_mate_zero F left right many ((law e).mpr rfl) off hit
  obtain ⟨w,m⟩ := p.total y v
  have eq : Same Q k j w := p.compatible live along (fun _ _ => Iff.rfl) h m
  refine ⟨w,?_,fun a ka wa => blank a ((eq a ka).mpr wa)⟩
  intro dead
  have ow : SameRow Q o w := fun a =>
    ⟨fun r => (zero a r).elim,fun r => (dead a r).elim⟩
  have oj : SameRow Q o j := fun a =>
    ⟨fun r => (zero a r).elim,fun r => (blank a r).elim⟩
  have col : ConstantRow K w e := by
    intro a
    exact ((whole e).mpr rfl w a e).mp
      ⟨o,a,e,left a,(rows _ _).mpr ow,hs_exact_name (fun _ => Iff.rfl),hs_exact_name (fun _ => Iff.rfl)⟩
  exact separate v
    ⟨e,j,x,o,row,⟨_,hs_exact_swap p,h⟩,xo,.inl ⟨oj,oj⟩⟩
    ⟨e,w,y,e,col,⟨_,hs_exact_swap p,m⟩,ye,.inr (hs_exact_name (fun _ => Iff.rfl))⟩

/-- If every live probe distinguishes blank from live, the
    operation sending all live pairs to any one chosen name satisfies
    the definition of an admissible probe sum. The only decision
    needed here is whether an individual point is blank. -/
theorem hs_exact_flat_sum (split : ∀ t, Origin Q t ∨ ¬ Origin Q t)
    (detect : ∀ k, ¬ Origin Q k → ∀ x, sx_quiet Q k x → Origin Q x)
    (hx : ¬ Origin Q x) (hy : ¬ Origin Q y) : IntrinsicSum Q x y o := by
  let T (i j z : X) := (Origin Q i ∧ z = j) ∨ (Origin Q j ∧ z = i) ∨
    (¬ Origin Q i ∧ ¬ Origin Q j ∧ z = o)
  have status {k i j} (live : ¬ Origin Q k) (s : Same Q k i j) : Origin Q i ↔ Origin Q j :=
    ⟨fun h => detect k live j (fun t r edge => h t ((s t r).mpr edge)),
      fun h => detect k live i (fun t r edge => h t ((s t r).mp edge))⟩
  have pass {k i u j v z w a} (live : ¬ Origin Q k) (s : Same Q k i u) (r : Same Q k j v)
      (h : T i j z) (g : T u v w) (ka : Radial Q k a) (hit : Q z a) : Q w a := by
    have f := status live s
    have l := status live r
    rcases h with ⟨b,rfl⟩|⟨b,rfl⟩|⟨n,m,rfl⟩
    · rcases g with ⟨_,rfl⟩|⟨d,_⟩|⟨n,_,_⟩
      · exact (r a ka).mp hit
      · exact ((l.mpr d) a hit).elim
      exact (n (f.mp b)).elim
    · rcases g with ⟨d,_⟩|⟨_,rfl⟩|⟨_,m,_⟩
      · exact ((f.mpr d) a hit).elim
      · exact (s a ka).mp hit
      exact (m (l.mp b)).elim
    rcases g with ⟨b,_⟩|⟨b,_⟩|⟨_,_,rfl⟩
    · exact (n (f.mpr b)).elim
    · exact (m (l.mpr b)).elim
    exact hit
  refine ⟨T,⟨?_,fun h _ => ⟨.inl ⟨h,rfl⟩,.inr (.inl ⟨h,rfl⟩)⟩,?_⟩,.inr (.inr ⟨hx,hy,rfl⟩)⟩
  · intro i j
    rcases split i with a|a
    · exact ⟨j,.inl ⟨a,rfl⟩⟩
    rcases split j with b|b
    · exact ⟨i,.inr (.inl ⟨b,rfl⟩)⟩
    exact ⟨o,.inr (.inr ⟨a,b,rfl⟩)⟩
  intro k i u j v z w live s r h g t kt
  exact ⟨pass live s r h g kt,pass live (fun a b => (s a b).symm)
    (fun a b => (r a b).symm) g h kt⟩

/-- In this case a column distinguishing zero from one makes
    the other face ambiguous at every live first argument. -/
theorem hs_exact_ambiguous (unit : ConstantRow K o e)
    (split : ∀ i, Origin (Links K) i ∨ ¬ Origin (Links K) i)
    (detect : ∀ k, ¬ Origin (Links K) k → ∀ i, sx_quiet (Links K) k i → Origin (Links K) i)
    (aLive : ¬ Origin (Links K) a) (bLive : ¬ Origin (Links K) b)
    (first : K a t o) (second : K b t e) (x : X) (live : ¬ Origin (Links K) x) :
    hs_mate K x t o ∧ hs_mate K x t e :=
  ⟨⟨e,o,a,o,unit,hs_exact_flat_sum split detect live aLive,first,
      .inl ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩⟩,
    ⟨e,o,b,e,unit,hs_exact_flat_sum split detect live bLive,second,
      .inr (hs_exact_name (fun _ => Iff.rfl))⟩⟩

#print axioms hs_exact_radial
#print axioms hs_exact_swap
#print axioms hs_exact_mate_zero
#print axioms hs_exact_transverse
#print axioms hs_exact_flat_sum
#print axioms hs_exact_ambiguous
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
