# 《序集与格》的有限属性规则闭包

[来源索引](SOURCE_INDEX.jsonl)登记第 40 章命题 40.1（第 14–25 行）。固定教材修订为
`32a22174cab00dc9d23eec24a82458d6df21a84c`，同时核对工作区、`HEAD`、
`origin/main` 和独立审校树 `83997163d3f29f98b34a71eba0de53a599d74e3a`
的章节字节。原样章节快照经 Math Workspace 核查无原生稳定锚，采用原文标题、行区间和双哈希定位。

| 教材分项 | Lean 对应 |
| --- | --- |
| 规则满足与同步更新 | `Rule`、`Model`、`step`、`mem_step`、`round` |
| 每次严格增长至少新增一项，预算轮起稳定 | `round_ssubset_succ_of_not_model`、`lt_budget_of_not_model`、`round_eq_saturate_of_budget_le` |
| 稳定值是包含输入的最小模型 | `step_eq_iff_model`、`round_subset_of_model`、`saturate_isLeast` |
| 扩张、单调、幂等及闭集 | `subset_saturate`、`saturate_monotone`、`saturate_idempotent`、`closureOperator_isClosed` |

[Saturation.lean](Saturation.lean)用有限属性类型 `α` 表示全集，用 `Finset α` 表示状态。
每轮首先筛出前提包含于旧状态的规则，再把这些规则的结论并入。对尚未稳定的第
`t` 轮，Lean 证明已有至少 `|A| + t` 项且下一轮还会增加，因此 `t < |M| − |A|`。
`closureOperator` 直接把预算轮的结果组装成 Mathlib 的 `ClosureOperator (Finset α)`。
