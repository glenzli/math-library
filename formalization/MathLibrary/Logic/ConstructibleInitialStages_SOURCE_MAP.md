# 可构造层的首次严格差异：形式化来源

- [稳定锚文稿](../../source-anchors/book-constructible-initial/01-constructible-initial.md) 与 [独立来源索引](../../source-anchors/book-constructible-initial/constructible-initial.jsonl)。
- `MathLibrary.Logic.ConstructibleInitialStages.first_strict_difference` 完整覆盖《逻辑与集合论》第十七章命题 17.2，一个源对象、一个锚定声明。直接使用 Mathlib 实际 `ZFSet`、`vonNeumann`、V 层基数和 Cantor 定理，不重复这些已有结果。检索无实际 constructible Def/L 首次差异现成定理。
- 依赖此前验证的 `MathLibrary.Logic.FiniteLevyReflection` 的原文基公式语法和域相对化语义（WorkResult `math1228-lean-finite-levy-reflection-validated`，tree `2978ffe99a05a139464eec10d8da85c76dcfe81a`，模块 SHA-256 `940e3c007369c8b4bee0767bb1be134f3af2cd74cfd4f970c08ae4bc041f559b`）。该依赖已随 4f25fe0 提交；本批未修改它。
- `DefCode M` 明确编码公式、有限参数个数与实际 M 成员参数元组。`definedSubset` 只在 M 层内解释全部量词，`Def` 是真实幂集中这些代码所选择的子集，证明其成员与实际存在代码等价；没有把任意外部子集直接作参数。对有限 M 的任意子集 X，枚举其实际成员并构造有限等式析取公式，空枚举为矛盾式，从实际求值证明恰得 X。空 M 也包括在内，符合 Def(∅) 的约定。
- `constructible_finite`、`constructible_omega` 和 `constructible_omega_succ` 是要求的实际初始递归后继/极限层。证明有限层相等和第一极限处相等，再通过原始公式到保留构造及自然数索引的有限树单射、有限乘积和可数依赖和的可数性、定义代码到 Def 成员的实际满射，得可数 M 的 Def 可数。Mathlib 已证 Vω 基数为 ℵ₀，Cantor 得其后继幂集基数严格大于 ℵ₀，结合真实子集关系推出严格包含。
- 该证明使用 Lean 外部有限公式求值，无关于 ZF 宇宙内统一真谓词或 ZF 公理独立性的声明。固定教材修订 `f73ece1cdfd773d4f2f57696e232a816b752c2c8`，源章 SHA-256 与历史独立核验记录精确一致；只覆盖要求的三项初始层结论，不宣称 17.1 一般构造层、附带遗传有限集刻画、ZFC 相对一致性或习题完成。
- 定向复现：`lake build MathLibrary.Logic.ConstructibleInitialStages`；`python3 verify_sources.py --index source-anchors/book-constructible-initial/constructible-initial.jsonl`（在 formalization 目录并包含前章依赖）。本批不改旧模块、共享入口及教材正文。
