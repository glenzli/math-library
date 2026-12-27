# 根树下闭集个数的极值

练习 3.5 对应正文第 145–153 行与配对解第 242–256 行。固定教材修订为 `32a22174cab00dc9d23eec24a82458d6df21a84c`，已与独审结果树和发布版本逐字节核对。原样章快照未识别到 Math Workspace 原生 `h-*` 锚点，索引采用固定修订、题面题解标识、原文区间和双 SHA-256。[教材第 3 章](../../../../../books/enumerative-algebraic-combinatorics/03_order_ideal_size_generating.md) · [对应题解](../../../../../books/enumerative-algebraic-combinatorics/SOLUTIONS.md)

- `tree_ideal_count_lower` 将空集与各顶点的主理想注入实际下闭集。`lower_eq_iff_endpoint_path` 把取等接到全体顶点构成某一主理想，再由根路径的覆盖与树的极大无环性得到完整的标准路径图同构，首顶点映到根。反向通过标准路径的遍历证明沿路径的两点可比，故非空理想由最大点生成。
- `tree_ideal_count_upper` 使用实际删根恒等式和有限子集计数。`nonchild_singleton_missing` 用根路径的首步孩子证明，删根后的非孩子单点子集不下闭。`upper_eq_iff_all_nonroot_children` 还验证所有非根点均为孩子时，删根后的任意子集均下闭。
- `both_bounds_equal_of_card_one_or_two` 验证一、二顶点时同时达到两个界。

隔离严格编译使用 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。6 个 Lean 例证核验单点路径与星形条件、两点计数和实际七点树。独立枚举检查 701 棵至多五点的带编号根树、5,948 个理想与 1,602 个遗漏祖先见证。来源重放含 25 个声明，内核传递公理审计含 42 个声明。[Lean 模块](TreeIdealCounts.lean) · [来源索引](SOURCE_INDEX.jsonl) · [项目复核说明](../../../../README.md)
