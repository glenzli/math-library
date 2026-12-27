# Mirsky 定理

本模块对应《序集与格》第三十六章第 13–18 行。索引用发布修订 `32a22174cab00dc9d23eec24a82458d6df21a84c` 的整章及区段 SHA-256 固定这一论断。该快照的原生 Math Workspace 锚点数为零。[教材第三十六章](../../../../../books/ordered-sets-and-lattices/36_dilworth_mirsky_and_chain_decomposition.md)

| 教材中的步骤 | Lean 对应 |
| --- | --- |
| 最长链有 $h(P)$ 个点，任一反链至多包含其中一点 | `height` 使用 Mathlib 的 `Set.chainHeight`。`height_attained` 取得实际最长链。`height_le_cover` 把这条链的点单射到任一反链覆盖的块标签，`height_le_partition` 应用于分割。 |
| $\rho(x)$ 是以 $x$ 为最大元素的最长链长度 | `rho` 取下区间的链高，`rho_attained` 验证一条取到该长度的链确实包含 $x$。 |
| 若 $x<y$，可把 $y$ 接上，得到 $\rho(x)+1\le\rho(y)$ | `append_to_chain` 验证新点加入后仍是链，最大点改变且点数恰好增加一。`rho_step` 将这条链与以 $y$ 结尾的最大长度比较。 |
| 按相同的 $\rho$ 值分块，最少恰有 $h(P)$ 个块 | `heightPartition_block` 给出实际纤维。每个标签均由最长链上的某一点取到，所得块非空、互不相交并覆盖整个偏序。`mirsky` 给出最小值，`empty_mirsky` 给出空偏序的零份情形。 |
| 覆盖关系可以跨过一个长度等级 | `cover_can_skip_level` 使用单点支和二点链支共用顶元的四点偏序。这个顶元覆盖单点支，单点支的最长链只含一个点，沿另一支到达顶元的链至少有三个点。 |

独立枚举核对了至多四点的全部 243 个有标号偏序，对每个偏序比较最长链和最少反链分割的大小。
