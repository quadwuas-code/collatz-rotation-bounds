import CollatzLib.SixApplyRows
namespace CollatzLib.CycleShape.FiveRuns.SixPrice.Radix
abbrev Weighted:=List (Nat×Row)
def mix (s:List Nat)(t:Site):Weighted→Lin
| []=>0
| (n,q)::r=>(q.expr s t).smul n+mix s t r
def usable (p:List Fact)(l:Weighted):Bool:=l.all (fun v=>v.2.usable p)
theorem mix_nn {d:Data}{s:List Nat}{ta:Site}(b:d.Core s ta)(ns:d.NoSave s){p:List Fact}
    (good:Valid d s p)(ls:Weighted)(ok:usable p ls=true):0 ≤ ev d (mix s ta ls):=by
  induction ls with
  | nil=>exact le_rfl
  | cons z rest ih=>
    rcases z with ⟨n,q⟩
    change ((_ && _)=true) at ok
    obtain ⟨h,hh⟩:=Bool.and_eq_true_iff.mp ok
    exact add_nonneg (mul_nonneg (by positivity:(0:ℝ)≤n) (q.true_of_good b ns good h)) (ih hh)

inductive Tree where
| leaf (den:Nat)(wt:Weighted)
| split (k:Fork)(left right:Tree)

def test (s:List Nat)(ta:Site)(p:List Fact):Tree→Bool
| .leaf n l=>decide (0 < n) && usable p l && check (.add (.smul n per) (mix s ta l))
| .split f a b=>test s ta (f.fact false::p) a && test s ta (f.fact true::p) b

theorem test_sound {d:Data}{s:List Nat}{ta:Site}(b:d.Core s ta)(ns:d.NoSave s)
    (tr:Tree)(p:List Fact)(ok:test s ta p tr=true)(good:Valid d s p):False:=by
  induction tr generalizing p with
  | leaf n wt=>
    change (_ && _ && _)=true at ok
    obtain ⟨hh,ck⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨nz,us⟩:=Bool.and_eq_true_iff.mp hh
    have np:0 < n:=of_decide_eq_true nz
    have pos:=mul_pos (show (0:ℝ)<n by exact_mod_cast np) b.positive
    have zero:=check_sound ck (point d)
    change (n:ℝ)*d.period+ev d (mix s ta wt)=0 at zero
    linarith only [pos,zero,mix_nn b ns good wt us]
  | split f l r lh rh=>
    obtain ⟨lok,rok⟩:=Bool.and_eq_true_iff.mp ok
    rcases split_good b good f with left|right
    · exact lh _ lok left
    · exact rh _ rok right

theorem root_sound {s:List Nat}{ta:Site}{tr:Tree}(h:test s ta [] tr=true)
    (d:Data)(b:d.Core s ta)(ns:d.NoSave s):False:=
  test_sound b ns tr [] h (by simp [Valid])
end CollatzLib.CycleShape.FiveRuns.SixPrice.Radix
