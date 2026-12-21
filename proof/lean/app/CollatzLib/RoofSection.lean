import CollatzLib.OddRoofBound
namespace CollatzLib.CycleShape.OddRoof

private theorem blocks (M g:Nat)(e:Nat→Nat):
    (∑i∈Finset.range (M*g),e i)=∑u∈Finset.range M,∑j∈Finset.range g,e (u*g+j):=by
  induction M with
  | zero=>simp
  | succ M ih=>rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

private theorem light_block {M g:Nat}(mp:0<M)(e:Nat→Nat):∃u,u<M ∧
    (∑j∈Finset.range g,e (u*g+j))≤(∑i∈Finset.range (M*g),e i)/M:=by
  let b:=∑i∈Finset.range (M*g),e i
  by_contra! none
  have low:∑_∈Finset.range M,(b/M+1)≤∑u∈Finset.range M,∑j∈Finset.range g,e (u*g+j):=by
    apply Finset.sum_le_sum;intro u hu;exact none u (Finset.mem_range.mp hu)
  rw [←blocks] at low;change (∑_∈Finset.range M,(b/M+1))≤b at low
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.mul_add,Nat.mul_one] at low
  change M*(b/M)+M≤b at low
  have de:=Nat.mod_add_div b M;have below:=Nat.mod_lt b mp;omega

/-- The k-orbit through each index meets any complete consecutive g-block
when the reduced k/g is invertible modulo M=a/g. -/
private theorem reach_block {M K g u i:Nat}(mp:1<M)(gp:0<g)(cop:K.Coprime M)(ul:u<M)(il:i<M*g):
    ∃r,(i+r*(K*g))%(M*g)∈(Finset.range g).image (fun j=>u*g+j):=by
  let t:=i/g;let z:=i%g;let v:=u+M-t
  have tl:t<M:=(Nat.div_lt_iff_lt_mul gp).mpr il
  have zl:z<g:=Nat.mod_lt _ gp
  have split:t*g+z=i:=Nat.div_add_mod' i g
  obtain ⟨inv,_,one⟩:=Nat.exists_mul_mod_eq_one_of_coprime cop mp
  let r:=inv*v
  have unit:(K*inv)≡1 [MOD M]:=by change (K*inv)%M=1%M;rw [one,Nat.mod_eq_of_lt mp]
  have uk:r*K≡v [MOD M]:=by
    have z:=unit.mul_right v
    simpa only [r,Nat.one_mul,Nat.mul_one,mul_assoc,mul_left_comm,mul_comm] using z
  have sum:t+r*K≡u [MOD M]:=by
    have d:=uk.add_left t
    have tv:t+v=u+M:=by dsimp [v];omega
    rw [tv] at d
    exact d.trans (show u+M≡u [MOD M] from Nat.add_mod_right u M)
  have stamp:(t+r*K)%M=u:=by change (t+r*K)%M=u%M at sum;rw [Nat.mod_eq_of_lt ul] at sum;exact sum
  let h:=(t+r*K)/M
  have form:u+M*h=t+r*K:=by have e:=Nat.mod_add_div (t+r*K) M;rw [stamp] at e;exact e
  have small:u*g+z<M*g:=by have m:=Nat.mul_le_mul_right g (show u+1≤M by omega);rw [Nat.add_mul,Nat.one_mul] at m;omega
  have arg:i+r*(K*g)=(u*g+z)+M*g*h:=by
    calc i+r*(K*g)=(t+r*K)*g+z:=by rw [←split];ring
         _=_:=by rw [←form];ring
  refine ⟨r,Finset.mem_image.mpr ⟨z,Finset.mem_range.mpr zl,?_⟩⟩
  rw [arg,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

/-- The additive term is just b/M, NOT n times the gcd, and the
coefficient of n is twice the number of odd-valuation mismatches. -/
theorem odd_roof_complexity {a k:Nat}(ap:0<a)(kp:0<k)(ka:k<a)(e:Nat→Nat)(ep:∀i,0<e i)(n:Nat):
    (binaryFactors a e n).card≤2*(bad a k e).card*n+(∑i∈Finset.range a,e i)/(a/a.gcd k)+1:=by
  let g:=a.gcd k;let M:=a/g;let K:=k/g
  have gp:0<g:=Nat.gcd_pos_of_pos_left k ap
  have ad:M*g=a:=Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have kd:K*g=k:=Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have cop:K.Coprime M:=(Nat.coprime_div_gcd_div_gcd gp).symm
  have Kp:0<K:=Nat.div_pos (Nat.le_of_dvd kp (Nat.gcd_dvd_right a k)) gp
  have Mbig:1<M:=by
    have sm:K<M:=(Nat.mul_lt_mul_right gp).mp (kd.trans_lt (ka.trans_le ad.ge));omega
  obtain ⟨u,ul,price⟩:=light_block (g:=g) (by omega:0<M) e
  let R:=(Finset.range g).image (fun j=>u*g+j)
  have reach (i:Nat)(il:i<a):∃r,(i+r*k)%a∈R:=by
    rw [←ad,←kd];apply reach_block Mbig gp cop ul;omega
  have cost: (∑i∈R,e i)≤(∑i∈Finset.range a,e i)/M:=by
    dsimp only [R];rw [Finset.sum_image (fun _ _ _ _ eq=>by omega),←ad];exact price
  exact (section_factor_bound (n:=n) ap e ep R reach).trans (by change _≤2*(bad a k e).card*n+(∑i∈Finset.range a,e i)/M+1;omega)
end CollatzLib.CycleShape.OddRoof
