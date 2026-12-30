import BPzReturn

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

/-- Compare t times one squared scan with m times the other.
    Both sides use the same clearing. -/
def BMcCmp (Q : X → X → Prop) (e o t m u v : X) : Prop :=
  ∀ x y a b, am_mul Q e o u u x → am_mul Q e o v v y →
    am_mul Q e o t x a → am_mul Q e o m y b → Within Q e o a b

/-- A comparison of two products persists after squaring both
    and multiplying by the same count t. -/
theorem bmc_weigh (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (au : am_mul Q e o a u p) (bv : am_mul Q e o b v q) (le : Within Q e o p q)
    (aa : am_mul Q e o a a c) (bb : am_mul Q e o b b d)
    (uu : am_mul Q e o u u x) (vv : am_mul Q e o v v y)
    (tx : am_mul Q e o t x i) (ty : am_mul Q e o t y j)
    (ci : am_mul Q e o c i m) (dj : am_mul Q e o d j n) : Within Q e o m n := by
  have hp := count_mul w ha hu au
  have hq := count_mul w hb hv bv
  obtain ⟨s,_,pp⟩ := cd_mul w hp hp
  obtain ⟨r,_,qq⟩ := cd_mul w hq hq
  exact be_mono w ht (be_both w hp hq le pp qq)
    (packet_commute w (aq_quad w au au aa uu pp) tx ci)
    (packet_commute w (aq_quad w bv bv bb vv qq) ty dj)

/-- Compose two squared comparisons through the intermediate pair. -/
theorem bmc_link (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hm : rc_count Q e o m)
    (hr : rc_count Q e o r) (hp : rc_count Q e o p)
    (hk : rc_count Q e o k) (hq : rc_count Q e o q)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (ru : am_mul Q e o r u c) (pa : am_mul Q e o p a d) (cd : Within Q e o c d)
    (kb : am_mul Q e o k b i) (qv : am_mul Q e o q v j) (ij : Within Q e o i j)
    (old : BMcCmp Q e o t m a b)
    (rk : am_mul Q e o r k h) (pq : am_mul Q e o p q g)
    (hh : am_mul Q e o h h A) (gg : am_mul Q e o g g B)
    (uu : am_mul Q e o u u x) (vv : am_mul Q e o v v y)
    (tx : am_mul Q e o t x s) (my : am_mul Q e o m y l)
    (As : am_mul Q e o A s z) (Bl : am_mul Q e o B l N) : Within Q e o z N := by
  obtain ⟨a₁,hA,aa⟩ := cd_mul w ha ha
  obtain ⟨b₁,hB,bb⟩ := cd_mul w hb hb
  obtain ⟨x₁,hX,ta⟩ := cd_mul w ht hA
  obtain ⟨y₁,hY,mb⟩ := cd_mul w hm hB
  obtain ⟨R₀,hR,rr⟩ := cd_mul w hr hr
  obtain ⟨P₀,hP,pp⟩ := cd_mul w hp hp
  obtain ⟨K₀,hK,kk⟩ := cd_mul w hk hk
  obtain ⟨Q₀,hQ,qq⟩ := cd_mul w hq hq
  obtain ⟨C₀,_,rs⟩ := cd_mul w hR (count_mul w ht (count_mul w hu hu uu) tx)
  obtain ⟨D₀,_,px⟩ := cd_mul w hP hX
  obtain ⟨E₀,_,ky⟩ := cd_mul w hK hY
  obtain ⟨F₀,_,ql⟩ := cd_mul w hQ (count_mul w hm (count_mul w hv hv vv) my)
  have left := bmc_weigh w ht hr hp hu ha ru pa cd rr pp uu aa tx ta rs px
  have right := bmc_weigh w hm hk hq hb hv kb qv ij kk qq bb vv mb my ky ql
  obtain ⟨G₀,_,py⟩ := cd_mul w hP hY
  obtain ⟨H₀,_,kpy⟩ := cd_mul w hK (count_mul w hP hY py)
  have mid := be_mono w hP (old a₁ b₁ x₁ y₁ aa bb ta mb) px py
  exact within_trans w
    (be_mono w hK (within_trans w left mid)
      (bhc_assoc w (aq_comm w (aq_quad w rk rk rr kk hh) (cd_axis w hK)) rs As) kpy)
    (be_mono w hP right (packet_commute w ky py kpy)
      (bhc_assoc w (aq_quad w pq pq pp qq gg) ql Bl))

#print axioms BMcCmp
#print axioms bmc_weigh
#print axioms bmc_link
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
