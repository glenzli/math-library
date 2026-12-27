# 对称群 S₃ 的整系数二阶上同调及限制

来源：《同调代数》第 17 章 [17.3 节](../../../books/homological-algebra/17_cohomology_transfer_and_double_cosets.md)，公式 (17.4) 后的独立 S₃ 实例，固定修订 32a22174cab00dc9d23eec24a82458d6df21a84c 的第 66 行。章 SHA256 6ab9ff5dd87015618303e32ea1418d1fe81b560540e677e75e8bd87da08fae33 与历史严格审校 laplace-audit-s4-homological-ch13-24-20261227（结果树 a8eb2c963e9919fe82d1f8d7f753b37198a88932）及当前工作树字节一致。

[Lean 源码](SymmetricThreeIntegralH2.lean) · [局部来源索引](SymmetricThreeIntegralH2_SOURCE_INDEX.jsonl)

## 正文实例的完整证明

- `S3` 是实际三字母全排列群；`halfClass` 为实际 ℚ/ℤ 商中 1/2 的类，已证明不为零且二倍为零。 `twice_zero_iff` 对任意类取有理代表 q，从二倍为零推出 2q 为整数，再按整数奇偶分解，得到所有二倍为零的类恰是零或 halfClass。
- `signToHalf` 复用 Mathlib 实际置换符号映射并传到有理商，得到真实加法 `signCharacter`。Mathlib 换位共轭关系使任意字符在换位上取同值，换位归纳给 `character_ext_swap`，实际换位二阶给值二倍为零。由此 `character_eq_zero_or_sign` 精确穷尽实际字符，且符号字符不为零。 `ZMod.lift` 由该字符生成真实 ZMod 2 双射加法映射；`integralH2S3` 经前一已验收的 [IntegralH2Characters](IntegralH2Characters.lean) 真实同构（WorkResult 树 ea16da65a91820b2bd27d995fd1276005587fa3d）得到实际 H²(S₃,ℤ) ≅ ℤ/2。
- 采用任意换位或三循环生成的实际子群 `Subgroup.zpowers`，证明基数分别为 2 或 3；实际子群字符由生成元的取值确定。真实 `characterPullback` 在换位子群上单射（换位决定字符）且满射（任意子群字符的生成元值只能为零或 1/2 类，由零或符号字符实现），在三循环子群上为零（符号实为 +1，故所有字符在生成元上为零）。
- 由前一真正上同调自然性，`integralH2S3_restrict_swap_isIso` 证明 Mathlib 实际群上同调限制为同构，`integralH2S3_restrict_threeCycle_zero` 证明真实限制为零态射。任意换位和任意三循环均适用，不依赖固定标号或预设阿贝尔化。

仅计此独立正文实例，非重复计公式 (17.4)，不计后续习题。未改旧模块、共享入口、教材或题解。局部来源索引精确列出 31 个声明，全部仅依赖允许的标准公理。
