# 根分支卷积与诱导分组的系数上界

根分支卷积对应第 75–82 行。练习 3.3 及其题解对应第 129–137 行和题解第 218–228 行。教材固定在 `32a22174cab00dc9d23eec24a82458d6df21a84c`，三段分别核对了独审树和发布版本。Math Workspace 在原样章快照中未识别到原生 `h-*`，索引采用固定修订、原文区间和双 SHA-256，配对解保留教材标识。[教材第 3 章](../../../../../books/enumerative-algebraic-combinatorics/03_order_ideal_size_generating.md) · [对应题解](../../../../../books/enumerative-algebraic-combinatorics/SOLUTIONS.md)

- `root_coeff_convolution` 从真实图树的路径分支递推提取系数。局部下闭集组按大小元组分纤维，每个纤维由各分支指定大小的下闭集独立组成。根占用一位。大小零的下闭集和只选根的下闭集各有一份。`root_coeff_no_children` 采用空下标反对角的和与积约定。
- `restrict_pair` 取理想与两诱导块的交集。`coeff_le_partition_product` 逐大小验证限制映射的图像基数上界。`coeff_lt_partition_product_of_cross` 构造原题解的局部对：左侧为空，右侧选满。若左点在右点下方，限制映射无法到达这个局部对，因此在右块大小处严格。`partition_coefficients_eq_iff_no_cross` 核验两个跨组方向和全系数相等的逆向。

隔离严格编译使用 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。6 个 Lean 例证核验空块、定向跨组、零孩子及实际多分支树。独立枚举核验 24 个小偏序、167 个有序划分、649 个系数与 148 次严格见证，以及 34 棵小根树的 187 个卷积系数。来源重放含 32 个声明，内核传递公理审计含 48 个声明。[Lean 模块](FiniteConvolution.lean) · [来源索引](SOURCE_INDEX.jsonl) · [项目复核说明](../../../../README.md)
