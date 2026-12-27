# 同一匹配与覆盖的链划分和反链证书

本模块对应《序集与格》第三十六章第 53 行。索引保留已发布修订 `32a22174cab00dc9d23eec24a82458d6df21a84c` 的整章与单行 SHA-256。固定快照的原生 Math Workspace 锚点数为零。[教材第三十六章第 53 行](../../../../../books/ordered-sets-and-lattices/36_dilworth_mirsky_and_chain_decomposition.md)

| 教材中的证书 | Lean 对应 |
| --- | --- |
| 一个匹配形成链划分 | `asStrictMatching` 保留 Kőnig 匹配的实际边集，交给既有路径根链划分。每条链以实际路径根为标签。 |
| 一个覆盖给出同样多的反链点 | `uncovered` 取左右两份都未被覆盖的原点。`uncovered_antichain` 用全部严格比较验证反链条件。集合并集的大小上界给出未覆盖点数的下界，根映射的单射给出上界。 |
| 每条对应的链恰取一点 | `uncoveredRootEquiv` 就是限制到未覆盖原点的实际根映射。`each_chain_exactly_one` 给出每个根的唯一代表。`konig_chain_antichain_witnesses` 用同一最大匹配和最小覆盖同时得到最大反链与最少链数。 |

独立枚举核对了至多四点的 243 个有标号偏序上的全部 795 对最优匹配与最优覆盖，其中允许反链代表与路径根是不同的点。[Kőnig 匹配与覆盖](../Konig/MatchingCovers.lean) · [匹配路径的链划分](../Matchings/PathPartitions.lean)
