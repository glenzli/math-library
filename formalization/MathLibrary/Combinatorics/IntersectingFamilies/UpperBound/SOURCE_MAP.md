# Erdős–Ko–Rado 上界与单星取等

本索引对应《相交族与位移法》第一章定理 1.3。第 44–48 行给出上界，第 49 行给出取等构造。两个区间同属一条教材定理，来源固定在 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`，索引记录整文件和各区间的 SHA-256。[教材第一章](../../../../../books/msc-05-intersecting-families-and-shifting/01_shifting_and_ekr_bound.md)

| 教材内容 | Lean 对应 |
| --- | --- |
| 底集与集合族 | `Fin n` 的元素以 `val + 1` 对应标号 $1,\ldots,n$。实际族的类型为 `Finset (Finset (Fin n))`。`Set.Sized k` 要求每个成员有 $k$ 个元素，`Set.Intersecting` 要求任意两个成员的交集非空。 |
| 第 44–48 行的上界 | 对自然数，$2k\le n$ 等价于 $k\le\lfloor n/2\rfloor$。`Finset.erdos_ko_rado` 在后一条件下给出 `F.card ≤ (n - 1).choose (k - 1)`。 |
| 第 49 行的取等 | 教材在 §1.1 规定 $1\le k$，因此在 $2k\le n$ 时可选 `c : Fin n`。`mem_uniform_star` 识别 `uniform_star k c` 为全部含中心 $c$ 的 $k$ 元集。`uniform_star_intersecting` 证明其相交性。`uniform_star_card` 配合 `Fintype.card_fin` 得到其基数为 $\binom{n-1}{k-1}$。[单星定义](../ReverseShifting/Star.lean) · [相交与基数](../EKREquality/Classification.lean) |

隔离 Lean 案例核对了自然数门槛转换、集合族语义以及从已存在声明得到上界和取等的完整签名。验证使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
