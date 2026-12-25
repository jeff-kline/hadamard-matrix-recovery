module

public import HadamardRecovery.FiniteCheck

/-! The two four-step rational tails, evaluated by the kernel. The starting values `1/4` and
`0.21` come from the enclosure descents of the paper and from its monotonicity argument; those
descents are not checked here. -/

@[expose] public section
namespace HadamardRecovery

/-- The erasure tail (`paper/main.tex`, line 746; `verification/tailcheck.py`): at observed
fraction `42499/100000`, with `d_m = 3` and `d_s = 1`, four steps from `1/4`, each rounded up in
millionths, give `152530, 58511, 8786, 200` millionths. The last value is at most `1/1000`, the
range of the cubic tail (`paper/main.tex`, line 548). -/
theorem tail_erasure :
    TailStep (42499 / 100000) 3 1 (1 / 4) (152530 / 10 ^ 6) ∧
    TailStep (42499 / 100000) 3 1 (152530 / 10 ^ 6) (58511 / 10 ^ 6) ∧
    TailStep (42499 / 100000) 3 1 (58511 / 10 ^ 6) (8786 / 10 ^ 6) ∧
    TailStep (42499 / 100000) 3 1 (8786 / 10 ^ 6) (200 / 10 ^ 6) ∧
    (200 / 10 ^ 6 : ℚ) ≤ 1 / 1000 :=
  ⟨tailStep_of_check 152530 (by decide +kernel), tailStep_of_check 58511 (by decide +kernel),
    tailStep_of_check 8786 (by decide +kernel), tailStep_of_check 200 (by decide +kernel),
    by norm_num⟩

/-- The channels tail (`paper/main.tex`, line 1007; `verification/channels.py`, lines 72 to 81):
at observed fraction `0`, with `d_m = d_s = 3`, four steps from `21/100`, each rounded up in
millionths, give `153091, 56542, 2268, 1` millionths. The last value is at most `1/1000`. -/
theorem tail_channels :
    TailStep 0 3 3 (21 / 100) (153091 / 10 ^ 6) ∧
    TailStep 0 3 3 (153091 / 10 ^ 6) (56542 / 10 ^ 6) ∧
    TailStep 0 3 3 (56542 / 10 ^ 6) (2268 / 10 ^ 6) ∧
    TailStep 0 3 3 (2268 / 10 ^ 6) (1 / 10 ^ 6) ∧
    (1 / 10 ^ 6 : ℚ) ≤ 1 / 1000 :=
  ⟨tailStep_of_check 153091 (by decide +kernel), tailStep_of_check 56542 (by decide +kernel),
    tailStep_of_check 2268 (by decide +kernel), tailStep_of_check 1 (by decide +kernel),
    by norm_num⟩

end HadamardRecovery
end
