# 《序集与格》固定属性的伪内涵与最小基

[来源索引](SOURCE_INDEX.jsonl)登记练习 41.4 及配对答案。固定修订为
`32a22174cab00dc9d23eec24a82458d6df21a84c`。题面与答案区间均核对工作区、
`HEAD`、`origin/main` 和独立审校树 `83997163d3f29f98b34a71eba0de53a599d74e3a`。
原样章节快照无 Math Workspace 原生锚，采用 `ch41-ex04`、`ch41-ex04-answer`
与原文字节哈希定位。

| 教材分项 | Lean 对应 |
| --- | --- |
| 每个输入取与固定属性集 (U) 的并 | `addFixedClosure`、`addFixedClosure_apply` |
| (U) 为空时无伪内涵，空基实现恒等闭包 | `no_pseudoIntent_of_add_empty`、`canonicalBasis_add_empty`、`saturate_empty_basis` |
| (U) 非空时空集是唯一伪内涵 | `pseudoIntent_iff_empty` |
| 真实单条空前提规则实现闭包，并达到最少一条 | `fixedRule`、`step_fixedRule`、`canonicalBasis_add_nonempty`、`saturate_fixedRule`、`one_le_card_of_represents` |

[Lean 实例](AddAttributes.lean)复用实际伪内涵递归、典范基、最少规则数定理和前向饱和。
在非空情形，若另一个集合是伪内涵，则它必须包含空集的闭包 (U)，由此已是闭集，
与伪内涵的条件矛盾。
