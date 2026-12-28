# 真 Yoneda 循环、商代表及乘 ζ 的核余核（练习21.4）

来源：《同调代数》第21章 [练习21.4](../../../books/homological-algebra/21_yoneda_products_for_truncated_polynomial_modules.md)，固定修订 `94e36a7e758ba3dc601f9973bd649eec7059996d`，67–71行，`ch21-ex04`，区间 SHA256 `8fea1027bdd708a2f8c47b075f92bdd0da487463847fe039d83ea48ac06ce7a8`，整章 SHA256 `a8007e5cc10831173e3ffd4d36d166d926c4960a819780d289e29e70b74e5565`。

配对 [练习21.4解答](../../../books/homological-algebra/SOLUTIONS.md#第二十一章)，固定修订同上，699–703行，`ch21-ex04-answer`，区间 SHA256 `2598a7008482ea8462be691bb2a865760b9065959d3fda55d567e7a83837ca74`，固定整册答案 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。两唯一 ID 块与严格独立数学审核 `laplace-audit-s4-homological-ch13-24-20261227` 树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 以及当前工作树相应 ID 块逐字一致。整册答案另有其它修改，不覆盖。

[Lean 源码](YonedaShiftKernelCokernel.lean) · [局部来源索引](YonedaShiftKernelCokernel_SOURCE_INDEX.jsonl)

复用 [TruncatedYonedaProducts](TruncatedYonedaProducts.lean)（SHA256 `d3d9a52d60cdaf9af6fa9ef52802c1f0345085268c22f70fc2c9140d3923f14f`）与 [TruncatedYonedaBases](TruncatedYonedaBases.lean)（SHA256 `b8d0943175886e85a5fb2e166218c210c3c2d912662bc0fae207f109c5c444c1`，冻结树 `4e95839f6447ded50cd96b1755fa30738a6794ad`）已实际证明的真正短正合扩张类、实际 Ext.comp 关系、连接映射与实际基。原文 $R=k[x]/(x^9)$、$A=M_6$，$b=3$，确认 $\ell=3,s=3,t=0$，所有结论适用于任意域。

## 核证内容

- `square_zero` 使用真正 Yoneda 平方关系和 ζ 的实际湮灭性质证明 η²=0；`eta_nonzero` 核证实际一次类非零。`oddCycleEquiv` 是真 Ext¹ 经真实长正合列与 Hom 识别到乘 x³ 的实际循环核的等价；`eta_cycle` 和 `eta_cycle_nonzero` 明确其循环值为 $x^3$，且此值真实不为零。`odd_cycle_image` 证明循环核就是 $x^3A$，`odd_boundary_zero` 证明真实入边界为零。
- `reduction` 是原循环块 $M_6$ 到 $M_3$ 的实际降商；`reduction_proj`、`reduction_surj`、`reduction_ker` 精确核证真正降商，核就是 $x^3A$。 `evenQuotEquiv` 因此真实地识别 $A/x^3A$ 与 Ext²，`evenQuotEquiv_proj` 明确任意多项式类映到其系数乘真实 ζ。 `square_even_representative` 确定真实 η² 对应偶商类 $x^3$；`x3_even_quotient_zero` 验证它确在偶商中为零。
- `firstBasis`、`secondBasis`、`thirdBasis` 是真实 Ext¹/²/³ 的实际 k 基。`firstBasis_cycle` 逐基核证真第一循环值 $x^{3+i}$（$i=0,1,2$）；`secondBasis_quotient` 逐基核证真第二商代表 $x^i$，即 $1,x,x^2$。
- `shift` 是实际乘真实 ζ 的 R 线性同构，`shift_apply` 明确用 Mathlib Ext.comp 表明实际乘法；`shift_basis` 核证三个实际基向量逐个对应第三次同指数基。 `shift_kernel`、`shift_range` 及 `shift_cokernel` 给出真实线性映射的核为零、像为全空间及真正余核商模是零模。

本练习固定题目、固定答案的循环/商代表、真乘法与核余核结论均核证。不另声称已经将任意次数的一般 Yoneda 类逐一比较至教材固定投射分解的 extMk 坐标，亦不冒认整个正文定理21.2的通用分次商 RingEquiv。
