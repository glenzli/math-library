# 《序集与格》前向闭包练习

[来源索引](SOURCE_INDEX.jsonl)登记第 40 章练习 40.1 和配对答案。
原文固定修订为 `32a22174cab00dc9d23eec24a82458d6df21a84c`。
题面和答案区间均核对工作区、`HEAD`、`origin/main` 和独立审校树
`83997163d3f29f98b34a71eba0de53a599d74e3a`。原样章节快照无 Math Workspace
原生锚，以 `ch40-ex01`、`ch40-ex01-answer` 及原文字节哈希定位。

| 题面与题解 | Lean 对应 |
| --- | --- |
| 四属性全集与三条具体规则 | `all_attributes`、`a_to_b`、`b_to_c`、`ac_to_d`、`rules` |
| 从 `{a}` 出发的三次严格增长及下一轮不变 | `rounds_from_a`、`closure_from_a` |
| 从 `{b}` 出发的稳定值及末条规则始终不触发 | `initial_rounds_from_b`、`rounds_from_b`、`closure_from_b`、`last_rule_disabled_from_b` |
| 反序逐条检查一次，得到 `{a,b}` 且下一轮还能加入 `c` | `reverseScan`、`reverse_scan_from_a`、`step_after_reverse_scan`、`reverse_scan_not_model`、`reverse_scan_ne_closure` |

[Lean 实例](ThreeRules.lean)用 `Fin 4` 的四个不同元素表示 `a,b,c,d`。同步轮次和闭包复用
[前向闭包](../Forward/Saturation.lean)。反序扫描使用三条规则的有序列表，
每条规则都读取前一条处理后得到的集合。
