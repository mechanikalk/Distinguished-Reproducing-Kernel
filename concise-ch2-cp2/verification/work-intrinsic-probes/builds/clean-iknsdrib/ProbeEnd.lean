import ProbeBase

/- A vanishing pointwise error preserves the endpoint. Reindexing
   with an explicit modulus also recovers a fast stream of approximants. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram (GaussianCode PointNear PointEncoded)
open NativeIncidencePlane (Numeral)

namespace Probes
open Flow
variable {X : Type} {Q : X → X → Prop} {e f i x : X}
variable {C D : Nat → GaussianCode} {c d : GaussianCode} {n m : Nat}

theorem near_weaken (h : Three Q e f i) (p : PointNear Q e f c d n) (le : m ≤ n) :
    PointNear Q e f c d m := by
  have drop {A B T : Nat} (b : B ≤ A) (small : A*n.succ < T + B*n.succ) :
      A*m.succ < T + B*m.succ := by
    obtain ⟨k,eq⟩ := Seed.Root.gap (Nat.succ_le_succ le)
    rw [eq,Nat.mul_add,Nat.mul_add B,← Nat.add_assoc T] at small
    exact Nat.lt_of_add_lt_add_right (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_right k b) _) small)
  apply (Flow.Bounds.near_iff h c d m).mpr
  exact drop (Nat.add_le_add (Bounds.crossed_le _) (Bounds.crossed_le _))
    ((Flow.Bounds.near_iff h c d n).mp p)

theorem near_tends (h : Three Q e f i) (sw : Sweep Q e)
    (near : ∀ n, PointNear Q e f (C n) (D n) n) (lim : Flow.Tends Q e f i D x) :
    Flow.Tends Q e f i C x := by
  have mob := mobile_of_sweep h sw
  intro c pos
  obtain ⟨t,et⟩ := encode h c
  have pt := (Flow.positive_code h t).mpr ⟨_,pos,et⟩
  obtain ⟨a,pa,chain⟩ := close_chain mob (endpoint_radial h lim) pt
  obtain ⟨j,_,mj,⟨k,inc,inv⟩,inside⟩ := radius_cofinal mob pa
  obtain ⟨n,nj⟩ := (Flow.mark_iff_numeral h j).mp mj
  have nk : Numeral Q e f n.succ k := ⟨j,nj,(projective_plus h _ _ _).mp inc⟩
  obtain ⟨_,pc,ea⟩ := (Flow.positive_code h a).mp pa
  obtain ⟨N,tail⟩ := lim _ pc
  refine ⟨N+n,?_⟩
  intro r late u eu
  obtain ⟨v,ev⟩ := encode h (D r)
  have vx := (Flow.ball_iff h ea v x).mpr (tail r (Nat.le_trans (Nat.le_add_right N n) late) v ev)
  have err := near_weaken h (near r) (Nat.le_trans (Nat.le_add_left n N) late)
  have uv := inside (radius_near mob mj inc inv ((Flow.near_iff h eu ev nk).mp err))
  exact (Flow.ball_iff h et u x).mp (chain vx (Continuity.ball_reverse mob pa uv))

#print axioms near_weaken
#print axioms near_tends
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute interchange two_way)

namespace Error
open Flow.Bounds

/- The signed numerator is the difference of two natural numbers.
   The common-denominator calculation keeps both parts throughout. -/
def directed (x y : Int) (a b k : Nat) :=
  (offset x y a b).1 * k < a*b + (offset x y a b).2 * k

theorem swap_offset (x y : Int) (a b : Nat) :
    offset y x b a = ((offset x y a b).2,(offset x y a b).1) := by
  dsimp only [offset]
  rw [Nat.add_comm,Nat.add_comm ((integer_pair (.lit y)).2*a)]

theorem add_numerators (x y z w a b c : Nat) :
    (x*b + y*a)*c + (w*c + z*b)*a = (x*c + z*a)*b + (y+w)*a*c := by
  rw [distribute,distribute,distribute,distribute y w,distribute,
    Nat.add_comm (w*c*a),Nat.add_add_add_comm,interchange x b c,
    interchange z b a,interchange w c a]

theorem directed_triangle {x y z : Int} {a b c k : Nat}
    (ha : 0 < a) (hc : 0 < c)
    (xy : directed x y a b (k+k)) (yz : directed y z b c (k+k)) :
    directed x z a c k := by
  let p := offset x y a b
  let q := offset y z b c
  let r := offset x z a c
  let v := integer_pair (.lit y)
  have high : p.1*c + q.1*a = r.1*b + (v.2+v.1)*a*c :=
    add_numerators (integer_pair (.lit x)).1 v.2 (integer_pair (.lit z)).2 v.1 a b c
  have low : p.2*c + q.2*a = r.2*b + (v.2+v.1)*a*c := by
    rw [Nat.add_comm v.2]
    exact add_numerators (integer_pair (.lit x)).2 v.1 (integer_pair (.lit z)).1 v.2 a b c
  have first : p.1*c*(k+k) < a*c*b + p.2*c*(k+k) := by
    rw [interchange p.1,interchange a c b,interchange p.2,← distribute]
    exact Nat.mul_lt_mul_of_pos_right xy hc
  have last : q.1*a*(k+k) < a*c*b + q.2*a*(k+k) := by
    rw [interchange q.1,interchange a c b,associate a b c,Nat.mul_comm a (b*c),
      interchange q.2,← distribute]
    exact Nat.mul_lt_mul_of_pos_right yz ha
  have sum := Bounds.together first last
  rw [high,low,distribute,distribute (r.2*b),← Nat.add_assoc (a*c*b)] at sum
  have short := Nat.lt_of_add_lt_add_right sum
  rw [interchange r.1 b k,interchange r.2 b k,← distribute] at short
  exact Nat.lt_of_not_le fun bad => Nat.not_le_of_gt short (Nat.mul_le_mul_right b bad)

#print axioms directed
#print axioms swap_offset
#print axioms add_numerators
#print axioms directed_triangle

def axisError (x y : Int) (a b k : Nat) :=
  directed x y a b k ∧ directed y x b a k

def codeError (c d : GaussianCode) (k : Nat) :=
  axisError c.re d.re c.den.succ d.den.succ k ∧
  axisError c.im d.im c.den.succ d.den.succ k

theorem error_reverse {k : Nat} (h : codeError c d k) : codeError d c k :=
  ⟨h.1.symm,h.2.symm⟩

theorem error_triangle {r : GaussianCode} {k : Nat} (u : codeError c d (k+k))
    (v : codeError d r (k+k)) : codeError c r k :=
  ⟨⟨directed_triangle (Nat.succ_pos _) (Nat.succ_pos _) u.1.1 v.1.1,
    directed_triangle (Nat.succ_pos _) (Nat.succ_pos _) v.1.2 u.1.2⟩,
   ⟨directed_triangle (Nat.succ_pos _) (Nat.succ_pos _) u.2.1 v.2.1,
    directed_triangle (Nat.succ_pos _) (Nat.succ_pos _) v.2.2 u.2.2⟩⟩

theorem error_of_near (h : Three Q e f i) {k : Nat}
    (p : PointNear Q e f c d n) (speed : k*k ≤ n.succ) : codeError c d k := by
  have lift {x y : Int} {a b : Nat} (pos : 0 < a*b)
      (t : Small (offset x y a b) (a*b) n) : axisError x y a b k := by
    refine ⟨smaller pos t speed,?_⟩
    unfold directed
    rw [swap_offset x y a b,Nat.mul_comm b a]
    exact smaller pos (Bounds.reverse t) speed
  have pos := Nat.mul_pos (Nat.succ_pos c.den) (Nat.succ_pos d.den)
  have q := (Bounds.near_iff h c d n).mp p
  dsimp only at q
  refine ⟨lift pos (restrict q),?_⟩
  rw [Nat.add_comm,Nat.add_comm (crossed _)] at q
  exact lift pos (restrict q)

theorem near_of_error (h : Three Q e f i) (p : codeError c d (n.succ+n.succ)) :
    PointNear Q e f c d n := by
  have square {x y : Int} {a b : Nat} (t : axisError x y a b (n.succ+n.succ)) :
      direct (offset x y a b)*(n.succ+n.succ) <
        (a*b)*(a*b) + crossed (offset x y a b)*(n.succ+n.succ) := by
    have rev := t.2
    unfold directed at rev
    rw [swap_offset x y a b,Nat.mul_comm b a] at rev
    exact two_way (n:=n.succ+n) t.1 rev
  exact (Bounds.near_iff h c d n).mpr (Bounds.together (square p.1) (square p.2))

#print axioms axisError
#print axioms codeError
#print axioms error_reverse
#print axioms error_triangle
#print axioms error_of_near
#print axioms near_of_error
end Error

/- Each coordinate is bounded at reciprocal precision 8(n+1).
   Two successive triangle estimates allow the three errors between
   a pair of approximants, with a fourth term of zero length. -/
def precisionAt (n : Nat) : Nat :=
  let k := n.succ + n.succ
  (k+k)+(k+k)

def lateIndex (n : Nat) := precisionAt n * precisionAt n

theorem lateIndex_mono (le : n ≤ m) : lateIndex n ≤ lateIndex m := by
  have a := Nat.add_le_add (Nat.succ_le_succ le) (Nat.succ_le_succ le)
  have b := Nat.add_le_add a a
  have c := Nat.add_le_add b b
  exact Nat.mul_le_mul c c

theorem lateIndex_late (n : Nat) : n ≤ lateIndex n := by
  have a := Nat.le_add_right n.succ n.succ
  have b := Nat.le_trans a (Nat.le_add_right _ (n.succ+n.succ))
  have c : n.succ ≤ precisionAt n := Nat.le_trans b (Nat.le_add_right _ _)
  have p : 0 < precisionAt n := Nat.lt_of_lt_of_le (Nat.succ_pos n) c
  exact Nat.le_trans (Nat.le_succ n) (Nat.le_trans c (Nat.le_mul_of_pos_right _ p))

theorem near_tail (h : Three Q e f i) (fast : Fast Q e f C)
    (near : ∀ n, PointNear Q e f (C n) (D n) n) {r s : Nat}
    (hr : lateIndex n ≤ r) (hs : lateIndex n ≤ s) : PointNear Q e f (D r) (D s) n := by
  have rapid := (Flow.speed_iff h).mpr fast
  have read {a b : GaussianCode} (p : PointNear Q e f a b (lateIndex n)) :
      Error.codeError a b (precisionAt n) := Error.error_of_near h p (Nat.le_succ _)
  have first := read (near_weaken h (near r) hr)
  have mid := read (rapid _ _ _ hr hs)
  have rest := read (rapid _ _ _ hs hs)
  have last := read (near_weaken h (near s) hs)
  exact Error.near_of_error h (Error.error_triangle
    (Error.error_triangle (Error.error_reverse first) mid) (Error.error_triangle rest last))

theorem near_fast (h : Three Q e f i) (fast : Fast Q e f C)
    (near : ∀ n, PointNear Q e f (C n) (D n) n) :
    Fast Q e f (fun n => D (lateIndex n)) :=
  (Flow.speed_iff h).mp fun _ _ _ a b =>
    near_tail h fast near (lateIndex_mono a) (lateIndex_mono b)

theorem near_sample_tends (h : Three Q e f i) (sw : Sweep Q e) (fast : Fast Q e f C)
    (near : ∀ n, PointNear Q e f (C n) (D n) n)
    (lim : Flow.Tends Q e f i (fun n => D (lateIndex n)) x) : Flow.Tends Q e f i C x :=
  cofinal_end h (mobile_of_sweep h sw) ((Flow.speed_iff h).mpr fast) lateIndex_late
    (near_tends h sw (fun n => near_weaken h (near (lateIndex n)) (lateIndex_late n)) lim)

#print axioms precisionAt
#print axioms lateIndex
#print axioms lateIndex_mono
#print axioms lateIndex_late
#print axioms near_tail
#print axioms near_fast
#print axioms near_sample_tends

/- A realized stream of approximants supplies a genuine endpoint. -/
theorem near_real (h : Three Q e f i) (sw : Sweep Q e) {C : Nat → GaussianCode}
    (fast : Flow.RapidCode Q e f C) {D : Nat → GaussianCode} {V : Nat → X}
    (near : ∀ n, PointNear Q e f (C n) (D n) n) (draw : Realizes Q e f i D V) :
    ∃ x, Flow.Tends Q e f i C x := by
  have speed := (Flow.speed_iff h).mp fast
  have sample : Realizes Q e f i (fun n => D (lateIndex n)) (fun n => V (lateIndex n)) :=
    fun n => draw (lateIndex n)
  obtain ⟨x,lim⟩ := h.point.limits.finish (u:=fun n => V (lateIndex n))
    ⟨_,sample,near_fast h speed near⟩
  exact ⟨x,near_sample_tends h sw speed near ((Flow.tends_iff h sample).mpr lim)⟩

#print axioms near_real
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
