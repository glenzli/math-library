# 真实 Yoneda 多项式倍元任意幂的非零判据（练习21.5）

来源：《同调代数》第21章 [练习21.5](../../../books/homological-algebra/21_yoneda_products_for_truncated_polynomial_modules.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，73–77行，`ch21-ex05`，区间 SHA256 `1e67b68629d97220dd68e20565bba1037a45117e9aaa60cd0b87d1987e7da79a`，整章 SHA256 `a8007e5cc10831173e3ffd4d36d166d926c4960a819780d289e29e70b74e5565`。

配对 [练习21.5解答](../../../books/homological-algebra/SOLUTIONS.md#第二十一章)，同固定修订，705–714行，`ch21-ex05-answer`，区间 SHA256 `ded5a434ae2cf82fb150de9689fcdbf563606674365bf804fac26d7f2b0f7155`，固定答案整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。两个唯一 ID 区间均与严格数学审校 `laplace-audit-s4-homological-ch13-24-20261227` 树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 的相应内容、当前工作树相应块逐字一致；不覆盖任何教材或其他工作。

[Lean 源码](YonedaCoefficientPowerCriterion.lean) · [局部来源索引](YonedaCoefficientPowerCriterion_SOURCE_INDEX.jsonl)

## 实际数学证明

- 复用已核证 [TruncatedYonedaProducts](TruncatedYonedaProducts.lean)（SHA256 `d3d9a52d60cdaf9af6fa9ef52802c1f0345085268c22f70fc2c9140d3923f14f`）与 [TruncatedYonedaBases](TruncatedYonedaBases.lean)（SHA256 `b8d0943175886e85a5fb2e166218c210c3c2d912662bc0fae207f109c5c444c1`，冻结树 `4e95839f6447ded50cd96b1755fa30738a6794ad`）真实短正合列、真乘法关系、真系数模及所有正次数真生成元。对任意域 $k$、互补长度 $a+b=m$。使用 `gap a b = a-b+(b-a)`，自然数截断减法正是原文 $s+t$。
- `xi` 是真 Ext 一次类 η 经真实系数 $p(x)$ 标量作用所得。`xiPower` 从真正零度单位递归调用实际 Mathlib Ext.comp，`xiPower_comp` 从实际结合律核证这些真幂的乘积，`xiPower_two` 从真实 η² 关系推出 $p(x)^2x^{s+t}$ 乘实际 ζ。`scalarStep` 核证每两次乘幂的正确系数。
- `xiPower_odd`、`xiPower_even` 对所有零基递归指标 $j$ 确定实际奇偶次幂。奇次 $2j+1$ 的系数精确 $p^{2j+1}x^{j(s+t)}$，实际正次生成元为 η 的 $j$ 次真 ζ 左迭代；偶次 $2j+2$ 的系数精确 $p^{2j+2}x^{(j+1)(s+t)}$，实际生成元为 ζ 的 $j$ 次真 ζ 左迭代。已核证 η、ζ 真实交换，故与原文顺序一致。这不是以预期公式定义新乘法。
- `oddGenerator_nonzero_iff`、`evenGenerator_nonzero_iff` 以真正的系数块 $M_\ell$ 到实际 Ext 群的线性等价核证：实际任意系数乘实际真生成元非零，当且仅当系数在 $R/(x^\ell)$ 非零，无额外湮灭。
- 原题解使用单位分解；本实现以等价且更直接的最低指数方法证明。 `X_pow_dvd_iff_trailing` 使用 Mathlib 真多项式系数的可除性、最低阶性质，证明 $X^N\mid p$ 等价最低非零指数至少 $N$；`trailing_pow` 从真多项式乘法最低阶加法定理推得 $p^n$ 的最低非零指数为 $n v$（域无零因子）。`coefficient_nonzero_iff` 在实际截断商中核证 $p^n x^e\neq0$ 等价 $nv+e<\ell$。 `power_nonzero_criterion` 严格覆盖所有正奇/偶次数，推出题目所求 $nv+\lfloor n/2\rfloor(s+t)<\ell$。 `xi_polynomial_nonzero`、`xi_trailing_below_length`、`xi_lowest_truncated_coefficient` 从题设真 ξ 非零推出 p 非零且最低指数严格低于 ℓ、该系数非零、以下各系数确为零，因此它确实是在模 $x^\ell$ 所读到的最低非零指数；`nonzero_power_iff` 在题目精确假设下给出充要条件。
- 原文例 $m=11,a=5,b=6,p=X+2X^2$：`examplePolynomial_coeff0/coeff1` 核证真正系数为0和1，`examplePolynomial_nonzero/trailing` 证明其最低指数确为1；没有使用 $2\neq0$，因而特征2同样适用。`example_nonzero_criterion` 化简判据为 $n+\lfloor n/2\rfloor<5$，`example_exponents` 得前四指数恰为1,3,4,6。 `example_first_three_nonzero`、`example_from_four_zero`、`example_first_zero_power` 证明真实前3幂非零、第四幂首次为零且以后所有幂为零。

这次完整证明练习及答案的实际任意幂公式和所有正次数非零判据、例题；并不冒认通用正文定理21.2按固定投射分解 extMk 的所有比较或整个标准商 RingEquiv。
