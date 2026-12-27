# 闭环域的 Lean 对应

本批对应《非阿基米德闭圆盘与闭环域》的已发布修订 `c1fd945e8a87405a2c3e1ccc9fe1d59601e31b3d`。行段、原文及原文摘录的 SHA-256 见[逐对象索引](SOURCE_INDEX.jsonl)。

原章通过 Markdown Book 标识章节和习题。本批在隔离的 Math Workspace 项目中从两条原文命题生成锚点。[来源对象](SOURCE_OBJECTS.md)保留逐字命题和对应标识。

| 教材对象 | 状态 | 对应证明 |
| --- | --- | --- |
| 命题 2.1 两变量 Tate 代数 | `proved` | `RestrictedBidisc` 用二重零收敛系数族表示受限级数，由实际形式乘积建立交换含幺 Banach 代数及 Gauss 范数，并证明有限系数多项式稠密。 |
| 定理 2.2 闭环域的归约与商范数 | `proved` | `CoefficientReduction` 给出后移、除法与轴上投影。`AnnulusQuotient` 把该投影接到真正的主理想商，证明理想闭、轴上展开唯一、商范数达到，以及商代数的完备性。 |

Lean 使用 4.29.1，Mathlib 固定在 `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。隔离目标通过实际构建，Math Workspace 验证了两个锚定声明。本批全部 189 条内核声明的传递依赖限于 Mathlib 使用的标准公理。

命题 2.3、2.4、2.5 和本章习题待继续形式化。公共入口由原维护者集成。
