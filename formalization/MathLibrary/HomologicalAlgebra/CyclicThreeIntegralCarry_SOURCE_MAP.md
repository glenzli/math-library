# 三阶循环群的整数进位上同调类（练习15.7）

来源：[同调代数第15章练习15.7](../../../books/homological-algebra/15_bar_resolution_and_shapiro.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，178–182行，`ha-bar-normalized-carry`，区间 SHA256 `771beec7de4457c1ee363a1f95b1686f8793df09b5009a22f0234cc3b62fd175`，固定整章 SHA256 `f9c53d82c81421bb08588384f1072dd6d715387dd04644045427a7e00846b675`。

配对 [解答15.7](../../../books/homological-algebra/SOLUTIONS.md#第十五章)，460–474行，`ha-bar-normalized-carry-solution`，区间 SHA256 `b11ec4c3e81716739159a61816dbe58b1640f63706540f144e6f696c641c8e74`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。非齐次余边界公式46–55行 SHA256 `1fb6dc7d30e18d2f035e1e3f5f71a502b985527151b02684a5586058e8ed347b`，这些精确区间在 HEAD、独立数学审校树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 和当前逐字一致。

[Lean 源码](CyclicThreeIntegralCarry.lean) · [局部来源索引](CyclicThreeIntegralCarry_SOURCE_INDEX.jsonl)

- 复用 [CyclicThreeCarryTable](CyclicThreeCarryTable.lean) 真正的 C3 群及元素穷尽/部分乘法，冻结树 `1ca4587fd08bcc66694b0ebcc5af4ac847afe433`，SHA256 `a5e710ee64dddd97c1bf499a563441af58cb0f336daeb816db84ef3eed44b02c` 与当前精确匹配。本题系数是实际整数，而非此前模3。
- `carry_table/normalized` 验证实际整数进位九个值与正规化；`total_carry_left/right` 核证两种合并顺序对应同一总进位，`carry_cocycle` 证真实 Mathlib cocycles₂。`fromCoordinates/coordinate_values/normalized_cochain_unique` 给任意 a,b 的唯一归一化一次上链；真正 d₁₂ 的 `boundary_normalized/normalized_boundary_coords` 得单位输入零与四值 (2a−b,a+b,a+b,2b−a)。
- `carry_not_boundary` 对任意一次上链证明实际非边界（单位输入迫使 f(1)=0，再把两坐标代入，整数中 3a=1 矛盾）；`exponentCochain` 是真实值(0,1,2)的上链，`thrice_carry_boundary` 在全体输入对核证 d₁₂ f=3c。
- `carryClass` 是真实 Mathlib H2π 的类；`class_nonzero/class_three_mul/class_exact_order` 证实际群上同调类精确加法阶3。
- 完整积分系数题答，并非重复旧模3计算；27 个真实 Lean 声明、标准公理和精确来源核验。仅本地冻结，无提交推送。
