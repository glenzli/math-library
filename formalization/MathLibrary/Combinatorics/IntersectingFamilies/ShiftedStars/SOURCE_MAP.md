# 已位移最优族的单星结构

本模块对应《相交族与位移法》第2章第 7–20 行及引理 2.1。教材固定在 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`，章节 SHA-256 为 `5b419aa57149184f2dcc2a48e3ef14da72cf5ba406dc00cdbb68ce5642d03457`。[教材来源](../../../../../books/msc-05-intersecting-families-and-shifting/02_star_uniqueness_and_reverse_shifting.md)

[来源索引](SOURCE_INDEX.jsonl)保存原文标题、行区间和双 SHA-256。原文有 0 个稳定 `h-*` 锚点，隔离 Math Workspace 配置有 0 个 Lean 项目。

| 声明 | 对应 |
| --- | --- |
| `center_in_without_last` | 若删末标号的第二支含有穿过中心的每个相应大小的子集，则第一支的每个成员都含该中心。假定第一支某个成员漏掉中心，从它与中心及末标号的补集中取 `k−2` 元集，得到原族中与它不交的成员。 |
| `pullBack` 与 `split_branches_shifted` | 用 `Fin.castSuccEmb` 将实际分裂的两支识别为较早标签上的族，并验证替换闭包传给两支。嵌入保持基数与不交关系。 |
| `shifted_extremal_is_star` | 假设 `1≤k`、`2*k<n`、一致性、相交性、实际位移闭包及原族达到经典上界。数学归纳只对删末标号的第二支使用。结论以双向成员条件表达原族等于完整单星。 |

模块复用已验收的末标号分裂 `LastLabelSplit.Splitting` 和单点位移 `ShiftPreservation.Singleton`，并调用 Mathlib 的 `Finset.erdos_ko_rado`。把两个分支的上界相加得到原族的实际大小，由 Pascal 恒等式得两支均取等。第一支可处在 `n-1=2k` 的边界，仍可用 EKR 上界。第二支始终满足严格的 `n-1>2(k-1)`，故归纳找到中心。所有原族成员含中心后，用单星的基数与原族极值基数相同得到相等。

本批完成引理 2.1。定理 2.4 的整段结论仍由其各自的来源登记处理。

复核使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。将两个依赖模块和本模块编译进同一私有 `.olean` 根，置于 Lake 解析后的 `LEAN_PATH` 首位，再从 `formalization/` 运行 `python3 verify_sources.py --index MathLibrary/Combinatorics/IntersectingFamilies/ShiftedStars/SOURCE_INDEX.jsonl`。
