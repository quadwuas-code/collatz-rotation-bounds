import CollatzLib.OctetBasin
namespace CollatzLib.CycleShape
theorem octet_join {X F f r m y p : ℕ} (wide:r+m<X)
    (a:octetBasin X F f r (2*m) (shortStep y) (3^shortOdd y*p)=true)
    (b:octetBasin X F f (r+m) (2*m) (shortStep (y+p)) (3^shortOdd (y+p)*p)=true) :
    octetBasin X F (f+1) r m y p=true := by
  rw [octetBasin]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  rw [if_neg (by omega),a,b];rfl

theorem octet_single {X F f r m y p : ℕ} (single:X≤r+m) (ok:octetDrop F r y=true) :
    octetBasin X F (f+1) r m y p=true := by
  rw [octetBasin]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  simp [ok]

theorem octet_step {f r y z : ℕ} (eq:jump8 y=z) (ok:octetDrop f r z=true) :
    octetDrop (f+1) r y=true := by rw [octetDrop];split <;> simp_all

theorem octet_done {f r y : ℕ} (lo:y<r) : octetDrop f r y=true := by
  cases f <;> simp [octetDrop,lo]
end CollatzLib.CycleShape

