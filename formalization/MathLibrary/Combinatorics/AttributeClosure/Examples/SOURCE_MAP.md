# 四属性闭集的字典序枚举

本模块核验《序集与格》第 40 章第 46–50 行。固定教材修订为 `32a22174cab00dc9d23eec24a82458d6df21a84c`，所引行段与发布版本、工作树和独审结果树逐字一致。该段的原生 Math Workspace 锚点数为零，索引保存整文件和行段的 SHA-256。 [教材原文](../../../../../books/ordered-sets-and-lattices/40_attribute_closure_and_lectic_enumeration.md)

| 教材结论 | Lean 核验 |
| --- | --- |
| 在 $a\Rightarrow b$ 与 $\{b,c\}\Rightarrow d$ 下取闭包 | `Mask.asFinset` 和 `Mask.ofFinset` 在实际属性子集与四个属性位之间互逆。`closed_iff_finset_rules` 验证两条规则恰好描述闭集。`closure` 先落实对 $b$ 的规则，再以更新后的 $b$ 判定是否加入 $d$。`closure_least` 核验结果是满足两条规则的最小上集。 |
| 教材列表恰有十个闭集，并按所给字典序出现 | `closed_finsets_exact` 双向核验全部闭集。`lectic_iff_firstDifference` 将比较落实到首个不同属性位。`exampleSets_lectic` 核验列表的严格顺序。 |
| 每次加入候选属性后取闭包，再检查较早位 | `nextClosure` 从 $d$ 向 $a$ 逐个试探。`exampleSets_steps` 核验九个实际后继和末项终止。`nextClosure_is_immediate` 在全部十六个位型中排除间隔闭集。`ab_try_last` 核验下一句所举的具体试探 $ab\to abd$。 |

[Lean 模块](FourAttributes.lean)
