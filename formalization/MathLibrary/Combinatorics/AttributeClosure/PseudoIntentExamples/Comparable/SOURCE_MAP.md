# 可比较伪内涵的交集

本模块核验《序集与格》习题 `ch41-ex03` 的第 60–64 行及对应题解第 1939–1943 行。两段与固定修订 `32a22174cab00dc9d23eec24a82458d6df21a84c`、发布和工作版本及独立审校树逐字一致。索引保存题面、题解和行段配对的哈希。 [题面](../../../../../../books/ordered-sets-and-lattices/41_pseudo_intents_and_minimum_implication_bases.md) · [题解](../../../../../../books/ordered-sets-and-lattices/SOLUTIONS.md)

`rules` 使用零起始下标表示 $a,b,c,d$，直接将 $a\Rightarrow b$ 和 $\{a,b,c\}\Rightarrow d$ 交给正式前向闭包。空集闭，$\{a\}$ 的闭包为 $\{a,b\}$，由递归定义得到 `singleton_isPseudoIntent`。$\{a,b,c\}$ 的不闭真子集恰为 $\{a\}$ 和 $\{a,c\}$。后者缺少 $\{a\}$ 的闭包中的 $b$，所以 `ac_not_pseudoIntent` 将它排除。剩下的真子伪内涵满足闭包包含条件，得到 `abc_isPseudoIntent`。

`comparable_pseudoIntents_nonclosed_intersection` 核验两个实际伪内涵满足严格包含，交集为不闭的 $\{a\}$。严格包含使这组见证落在引理 41.2 的不可比假设范围之外。 [Lean 模块](NonclosedIntersection.lean)
