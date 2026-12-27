# 二元 Singer 习题 2.1

本模块使用例 2.1 已构造的二元三次商域、$X$ 的剩余类 $\theta$ 和实际 Singer 标签集。习题 `ch02-ex01` 与解答 `ch02-ex01-answer` 固定在 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`，索引分别保留文件与行段 SHA-256。两个源文件均无 Math Workspace 原生对象锚点。 [习题](../../../../../books/msc-05-cyclic-difference-sets-and-symmetric-designs/02_singer_difference_sets_from_trace.md) · [题解](../../../../../books/msc-05-cyclic-difference-sets-and-symmetric-designs/SOLUTIONS.md#第二章)

| 题解断言 | Lean 核验 |
| --- | --- |
| $\theta^3=\theta+1$，$\theta^5=\theta^2+\theta+1$，$\theta^6=\theta^2+1$ | 复用 `theta_cube`。在同一商域用 `theta_fourth` 和特征二运算得到 `theta_fifth`、`theta_sixth`。 |
| 三个指定幂的域迹均为 $1$ | `trace_unit_one` 把底域单位的迹写成模二的扩张次数 $3$。由迹的线性和已证的两个迹零值得到三个 `*_trace_one` 等式。 |
| 差 $6$ 唯一表示为 $1-2$，包含 $6,0$ 的平移量为 $5$ | `difference_six_iff` 在实际标签集 $D$ 中核对有序表示。`shift_through_six_and_zero_iff` 把两个点各减去平移量，由差的唯一表示求出平移量。 |
| 唯一区组为 $D+5=\{6,0,2\}$ | `shift_five_eq` 计算平移。`blocks_through_six_and_zero` 证明实际发展区组族中含该点对的部分恰为这个单元素区组集。 |

幂、迹和标签语义复用 [二元 Singer 实例](../BinaryExample/Cubic.lean)，区组族复用 [差集发展](../../DifferenceSets/Development.lean)。模七有限比较与独立商多项式枚举分别核对了有序差和平移。
