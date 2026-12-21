import CollatzLib.Bigram
import CollatzLib.FiniteRays
namespace CollatzLib.CycleShape
open Collatz

/-- Multiplicative contraction of the homogeneous part on an actual path. -/
def gain (k n : ℕ) : ℚ := (2:ℚ)^halves (trace k n)/(3:ℚ)^oddSteps (trace k n)

theorem gain_pos (k n : ℕ) : 0<gain k n := by unfold gain;positivity

theorem gain_add (i j n : ℕ) : gain (i+j) n=gain i n*gain j (iterate i n) := by
  unfold gain;rw [trace_add,halves_append,odd_append,pow_add,pow_add];ring

/-- The endpoint is at least as contracting as every prefix. -/
def PathTop (k n : ℕ) : Prop := ∀j≤k, gain j n≤gain k n

theorem top_ratio {k n : ℕ} (top : PathTop k n) :
    3^oddSteps (trace k n)≤2^halves (trace k n) := by
  have h:=top 0 (Nat.zero_le _)
  have z : gain 0 n=1 := by simp [gain,trace,halves,oddSteps]
  rw [z] at h
  unfold gain at h
  have c:=(le_div_iff₀ (by positivity : 0<(3:ℚ)^oddSteps (trace k n))).mp h
  rw [one_mul] at c;exact_mod_cast c

theorem top_tail {k n : ℕ} (top : PathTop (k+1) n) : PathTop k (step n) := by
  intro j hj
  have h:=top (1+j) (by omega)
  rw [show k+1=1+k by omega,gain_add 1 j,gain_add 1 k] at h
  exact (mul_le_mul_iff_right₀ (gain_pos 1 n)).mp h

/-- An exact upward additive budget, valid even if earlier prefixes
expanded dramatically. It depends only on the number of the odd letters. -/
theorem top_offset {k n : ℕ} (top : PathTop k n) :
    3*offset (trace k n)≤oddSteps (trace k n)*2^halves (trace k n) := by
  induction k generalizing n with
  | zero => simp [trace,oddSteps]
  | succ k ih =>
    have tail:=ih (top_tail top)
    have ratio:=top_ratio top
    by_cases even : n%2=0
    · simp only [trace,even,ite_true,offset_even,oddSteps,halves,pow_succ]
      nlinarith only [tail]
    · simp only [trace,even,ite_false,offset_odd,oddSteps,halves,pow_succ] at ratio ⊢
      nlinarith only [tail,ratio]

theorem top_height {k n : ℕ} (top : PathTop k n) :
    3*iterate k n≤3*n+oddSteps (trace k n) := by
  let U:=2^halves (trace k n)
  let V:=3^oddSteps (trace k n)
  have up : 0<U:=Nat.two_pow_pos _
  have eq:=affine k n
  change U*iterate k n=V*n+offset (trace k n) at eq
  have off:=top_offset top
  change 3*offset (trace k n)≤oddSteps (trace k n)*U at off
  have rat : V≤U:=top_ratio top
  apply (Nat.mul_le_mul_left_iff up).mp
  nlinarith only [eq,off,Nat.mul_le_mul_right n rat]

theorem top_suffix {k n : ℕ} (top : PathTop k n) {p : ℕ} (hp : p≤k) :
    PathTop (k-p) (iterate p n) := by
  intro t ht
  have h:=top (p+t) (by omega)
  have total:=gain_add p (k-p) n
  rw [Nat.add_sub_of_le hp] at total
  rw [gain_add,total] at h
  exact (mul_le_mul_iff_right₀ (gain_pos p n)).mp h

/-- The same phase is a contraction record once per turn. Equivalently,
every backwards suffix ending at this phase has nonexpansive multiplier. -/
def RecordPhase (k n i : ℕ) := PathTop k (iterate i n)

theorem record_exists {k n : ℕ} (hn : 0<n) (hk : 0<k) (ret : iterate k n=n) :
    ∃i<k, RecordPhase k n i := by
  obtain ⟨i,ii,top⟩:=Finset.exists_max_image (Finset.range k) (fun t=>gain t n) ⟨0,Finset.mem_range.mpr hk⟩
  have hi:=Finset.mem_range.mp ii
  have glob : 1≤gain k n := by
    unfold gain;apply (le_div_iff₀ (by positivity)).mpr
    rw [one_mul];exact_mod_cast (pow_gap hn hk ret).le
  have key (j : ℕ) (hj : j≤k) : gain (i+j) n≤gain i n*gain k n := by
    by_cases early : i+j<k
    · have ht:=top (i+j) (Finset.mem_range.mpr early)
      exact ht.trans (by simpa using mul_le_mul_of_nonneg_left glob (gain_pos i n).le)
    · have late : k+(i+j-k)=i+j := by omega
      have prev:=top (i+j-k) (Finset.mem_range.mpr (by omega))
      rw [←late,gain_add,ret,mul_comm (gain k n)]
      exact mul_le_mul_of_nonneg_right prev (gain_pos k n).le
  refine ⟨i,hi,?_⟩
  intro j hj
  have h:=key j hj
  have p1:=gain_add i k n;have p2:=gain_add k i n
  rw [ret,Nat.add_comm k i,mul_comm (gain k n)] at p2
  have fin : gain k (iterate i n)=gain k n := (mul_left_cancel₀ (gain_pos i n).ne' (p1.symm.trans p2))
  rw [gain_add,←fin] at h
  exact (mul_le_mul_iff_right₀ (gain_pos i n)).mp h

private theorem rotation_odd {k n : ℕ} (ret : iterate k n=n) (i : ℕ) :
    oddSteps (trace k (iterate i n))=oddSteps (trace k n) := by
  have e : trace (i+k) n=trace (k+i) n := by rw [Nat.add_comm i k]
  rw [trace_add i k,trace_add k i,ret] at e
  have h:=congrArg oddSteps e
  simp only [odd_append] at h;omega

/-- Every contraction record is within a/3 ABOVE EVERY member of the same
cycle, where a is the total odd count. No uniform tiling or repeated word
is assumed. In particular all such distinguished phases are in a narrow
absolute interval just above the global minimum. -/
theorem record_band {k n i : ℕ} (ret : iterate k n=n) (hi : i<k)
    (top : RecordPhase k n i) (s : ℕ) (hs : s<k) :
    3*iterate i n≤3*iterate s n+oddSteps (trace k n) := by
  let x:=iterate i n
  have cyc : iterate k x=x := by dsimp [x];rw [←iter_add,Nat.add_comm,iter_add,ret]
  have pos : ∃p≤k,iterate p x=iterate s n := by
    by_cases order : i≤s
    · exact ⟨s-i,by omega,by dsimp [x];rw [←iter_add,Nat.add_sub_of_le order]⟩
    · refine ⟨k-i+s,by omega,?_⟩
      dsimp [x];rw [←iter_add,show i+(k-i+s)=k+s by omega,iter_add,ret]
  obtain ⟨p,hp,ep⟩:=pos
  have endv : iterate (k-p) (iterate p x)=x := by rw [←iter_add,Nat.add_sub_of_le hp,cyc]
  have length:=trace_add p (k-p) x
  rw [Nat.add_sub_of_le hp] at length
  have total:=congrArg oddSteps length
  rw [odd_append] at total
  have eq : oddSteps (trace k x)=oddSteps (trace k n):=rotation_odd ret i
  have sum:=top_height (top_suffix top hp)
  change 3*iterate (k-p) (iterate p x)≤3*iterate p x+oddSteps (trace (k-p) (iterate p x)) at sum
  rw [endv] at sum
  change 3*x≤3*iterate s n+oddSteps (trace k n)
  rw [←ep,←eq];omega
/-- Sharing a forward trace at two distinct record states forces its
halving power to fit in the global narrow band. The observed blocks need
not have the same length as any partition of the cycle. -/
theorem repeat_at_records {k n i j ell : ℕ} (ret : iterate k n=n) (hi : i<k) (hj : j<k)
    (ri : RecordPhase k n i) (rj : RecordPhase k n j) (ne : iterate i n≠iterate j n)
    (same : trace ell (iterate i n)=trace ell (iterate j n)) :
    3*2^halves (trace ell (iterate i n))≤oddSteps (trace k n) := by
  let x:=iterate i n
  let y:=iterate j n
  let U:=2^halves (trace ell x)
  have md : x≡y [MOD U] :=same_trace_mod same
  have d1:=record_band ret hi ri j hj
  have d2:=record_band ret hj rj i hi
  change 3*x≤3*y+oddSteps (trace k n) at d1
  change 3*y≤3*x+oddSteps (trace k n) at d2
  change x≠y at ne
  change 3*U≤_
  rcases lt_or_gt_of_ne ne with h|h
  · have dv:=(Nat.modEq_iff_dvd' h.le).mp md
    have cut:=Nat.le_of_dvd (Nat.sub_pos_of_lt h) dv
    omega
  · have dv:=(Nat.modEq_iff_dvd' h.le).mp md.symm
    have cut:=Nat.le_of_dvd (Nat.sub_pos_of_lt h) dv;omega

end CollatzLib.CycleShape
