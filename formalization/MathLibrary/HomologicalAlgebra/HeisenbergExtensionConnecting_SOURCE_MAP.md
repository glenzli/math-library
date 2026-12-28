# 二维 Heisenberg 系数扩张的真正长正合列连接映射（练习29.5）

来源：《同调代数》第29章 [练习29.5](../../../books/homological-algebra/29_lie_algebra_cohomology_products_and_coefficients.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，91–95行，`ch29-ex05`，区间 SHA256 `5ddbc9984489612fc1bf1d9d2f1d67c29530d76813f62779148c98afaf802705`，整章 SHA256 `99a8e2144330c682744c9a6bb4a3a01c6853397aa05732856de23a56e8858910`。

配对 [练习29.5 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十九章)，1037–1041行，`ch29-ex05-answer`，区间 SHA256 `75190d5114871ead163b476aa4f65959d716ee8ad039ff760488434c54a8209b`，整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。正文例29.2 的42–54行区间 SHA256 `e5aff4ae851c2e0dca3f2457786a0541de63fe6016bdec0d2bf0b0627a4e6a12`。三个精确区间在固定 HEAD、严格独立数学审校 `laplace-audit-s4-homological-ch25-36-20261227`（冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726`）及当前逐字一致。

[Lean 源码](HeisenbergExtensionConnecting.lean) · [局部来源索引](HeisenbergExtensionConnecting_SOURCE_INDEX.jsonl)

## 真实系数李模及真正 CE 短正合复形

- 复用原真实 LieAlgebra、外幂真实对偶 CE 及真实平凡系数上同调楔积前置。前置已本地冻结，当前逐字一致：`HeisenbergTwistedCohomology.lean` tree `268fa4f38650f9f35ff94600a70df878a1751452`，SHA `db455f1954aa03ab71edd96c30b32473a81a78fd42878beaabfdd81c191ce6e1`；`HeisenbergCupPairing.lean` tree `1d3307c479be626f2b90dbcc33eb5fc210f5563f`，SHA `e4801df031539b739deae02e5c48ceae21d8b668e9a3861b389f20c829e1657a`。没有改动前置。
- `nilLieRingModule/nilLieModule` 真二维系数李模，坐标(m₀,m₁) 的真实作用 x m₁=m₀、x m₀=0、y,z作用零；实际第一分量子模及第二分量商均平凡，分别以 `nilAction_submodule/quotient` 核证。 `pairCoIso` 是从真外幂的 k² 值线性映射至两个真线性对偶的真实同构。
- `wedgeA0/1/2_formula` 对任意输入给实际 a 楔积公式。`block0/1/2_formula` 核证任意真实向量及真实系数上链的全部 CE 作用和括号项：分块微分准确为 (d₀α+a∧β,d₀β)，坐标分块不只是定义而未验算的矩阵。`wedgeA_anticomm/block_square/Ed_square` 核验平方零。`E` 真 CochainComplex，`incl/proj` 是真实复形映射，`S_shortExact` 以真实逐项单射、满射、像核相等验证真实系数短正合复形。

## 实际连接映射的完整计算

- `connecting` 就是标准 Mathlib `ShortExact.δ` 的真长正合列连接态射，并非另行定义成 a 楔积。`classMor/classVal` 给真实闭元的同调类，`elemPair` 为实际提升(0,ω)。`connecting_classMor` 通过真正 snake `δ_eq`，核验取提升、求实际微分、回到左侧的实际原像 a∧ω，从而任意闭元的实际连接类为 [a∧ω]。
- `classMor1_kernel/classVal1_eq`、`classMor2_quotient/classVal2_eq`、`classMor3_form/classVal3_eq` 使用真实同调自然性、实际短复形循环/余循环投影，证明上述代表类恰对应前置29.3的真实核、边界商及三次外幂类。因此 `connecting1_cup/connecting2_cup` 对任意真正同调类证明实际连接映射就是左乘 [a]。
- `connecting1_zero` 给真实 H¹→H² 连接映射为0；`connecting2_hac/hbc` 给真实 H²→H³ 在 [a∧c]、[b∧c] 上分别0、[a∧b∧c]；`connecting2_surj/connecting2_rank` 得真正满射、秩1。

原题及配答实际数学结论完整核验；未额外声称一般 CE 与 Ext 的比较。只本地冻结，06:00以后不提交不推送。
