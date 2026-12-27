# 《序集与格》保留属性的闭包

[来源索引](SOURCE_INDEX.jsonl)登记练习 40.4 及配对答案。
原文固定修订为 `32a22174cab00dc9d23eec24a82458d6df21a84c`。
题面与答案字节均核对工作区、`HEAD`、`origin/main` 和独立审校树
`83997163d3f29f98b34a71eba0de53a599d74e3a`。原样章节快照无 Math Workspace
原生锚，采用 `ch40-ex04`、`ch40-ex04-answer` 与原文字节哈希定位。

| 教材分项 | Lean 对应 |
| --- | --- |
| 把保留属性的有限子集嵌入原属性集合，再取交 | `ambient`、`project`、`ambient_project_eq_inter` |
| 投影映射的扩张性和单调性 | `subset_project`、`project_monotone` |
| 投影再闭包的夹逼等式、幂等性和闭包算子 | `ambient_closure_project`、`project_idempotent`、`projectedClosureOperator` |
| 原规则通过隐藏属性推出保留属性 | `hidden_attribute_chain`、`projected_chain_closure` |
| 按实际前件与结论过滤规则后的结果 | `retainedRules`、`chain_rules_discarded`、`discarded_rule_closure`、`discarded_rule_closure_ne_projected` |

[Lean 实现](RetainedAttributes.lean)在 `Finset P` 上构造闭包算子。模仿教材的夹逼，
先由原闭包的单调性与幂等性证明投影值在原集合中的闭包不变，再把这个等式限制到 `P`。
反例的原规则与筛除后的规则均使用[已验证的前向闭包](../Forward/Saturation.lean)求值。
