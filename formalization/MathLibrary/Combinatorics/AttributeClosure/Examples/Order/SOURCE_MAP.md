# 闭集格与四属性字典序后继

本模块核验《序集与格》习题 `ch40-ex02`、`ch40-ex03` 及各自题解。固定教材修订为 `32a22174cab00dc9d23eec24a82458d6df21a84c`。索引保存四个原样行段的 SHA-256 和 Markdown Book 配对标识，各段与发布版本、工作树和独审结果树逐字一致。原生 Math Workspace 锚点数为零。 [题面](../../../../../../books/ordered-sets-and-lattices/40_attribute_closure_and_lectic_enumeration.md) · [题解](../../../../../../books/ordered-sets-and-lattices/SOLUTIONS.md)

| 习题 | Lean 核验 |
| --- | --- |
| 40.2 闭集格的交与并 | 使用 Mathlib 的 `ClosureOperator.Closeds` 及其 Galois 插入，核验二元和任意族的闭交为原集合的交，闭并为原集合并后取闭包。空交为全集，空并为闭包作用于空集。实际四属性规则下，`closedB`、`closedC` 是闭单点集，`b_union_c_not_closed` 和 `b_join_c` 给出普通并的反例与闭并 $\{b,c,d\}$。 |
| 40.3 具体后继试探 | `indexedClosure` 将两条实际规则的闭包搬到 $a,b,c,d$ 的零起始下标。`bd_skip_fourth` 核实当前已有 $d$，`bd_third_trial` 核实前缀保留 $b$，闭包得到 $bcd$；接着 `bcd_first_trial` 核实唯一可用位置为 $a$，实际两步得到 $bd\to bcd\to ab$。从空集试加 $a,d$ 分别接受 $ab,d$，`d_before_ab` 核验 $d$ 更早，`empty_fourth_is_largest` 和 `empty_next` 核验实际逆序扫描选 $d$。 |

[Lean 模块](ClosureLatticeAndNext.lean) · [两规则闭包](../SOURCE_MAP.md) · [通用字典序后继](../../Next/SOURCE_MAP.md)
