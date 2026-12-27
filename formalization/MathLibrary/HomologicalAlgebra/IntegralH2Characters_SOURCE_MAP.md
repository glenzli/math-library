# 有限群整系数二阶上同调与有理数模整数的字符

来源：《同调代数》第 17 章 [17.3 节](../../../books/homological-algebra/17_cohomology_transfer_and_double_cosets.md)，公式 (17.4) 及证明（含自然性），固定修订 32a22174cab00dc9d23eec24a82458d6df21a84c 的 58–64 行。章 SHA256 6ab9ff5dd87015618303e32ea1418d1fe81b560540e677e75e8bd87da08fae33 与历史严格审校 laplace-audit-s4-homological-ch13-24-20261227（结果树 a8eb2c963e9919fe82d1f8d7f753b37198a88932）及当前工作树字节一致。

[Lean 源码](IntegralH2Characters.lean) · [局部来源索引](IntegralH2Characters_SOURCE_INDEX.jsonl)

## 公式 (17.4) 完整证明

- `intInRat` 为真正整数线性嵌入；`RatModInt` 为有理数模去整数子模的实际商，`ratQuotient` 为商映射。`coefficientSequence_shortExact` 在实际平凡表示范畴中证明这三对象及两个箭头的短正合性。
- `rational_cohomology_vanishes` 用有理数乘非零自然数的实际双射及已内核核验的 [FiniteGroupCohomologyDetection](FiniteGroupCohomologyDetection.lean)（WorkResult 树 acc1cb1c849621b10d1245aeab02adee1486b96c），得到所有正次数真正群上同调为零。
- `connectingIso` 为 Mathlib 长正合列中实际连接态射 H¹(G,ℚ/ℤ) → H²(G,ℤ) 的同构，而 `connectingIso_hom` 核验其正向态射确为该连接态射；`integralH2IsoCharacters` 取逆后复合 Mathlib 真 H¹ 与加法字符的标准同构，得到真正的 H²(G,ℤ) ≅ Hom(G,ℚ/ℤ)，不只比较基数。
- `cochainSequenceMap` 的每个分量为实际 Mathlib 群上链映射，两箭头交换；`connecting_naturality` 应用真实连接态射自然性；`characterPullback` 字面定义为沿群同态预复合，`characterH1_naturality` 用真实 H¹ 的循环代表计算证明交换。
- `integralH2IsoCharacters_naturality` 由上述两自然性给出公式 (17.4) 对任意有限群同态的交换图，因此包括真正的群上同调限制和共轭映射（平凡系数）。具体使用 Mathlib 的 `groupCohomology.map`，不要求额外比较或假设限制态射。

该对象复用已有转移、Mathlib 短正合列和 H¹ 结果，不重写基础库。不计后续 S₃ 实例及其他命题或练习。未改旧模块、共享入口、教材及题解；局部来源索引精确列出 18 个声明，仅依赖标准公理。
