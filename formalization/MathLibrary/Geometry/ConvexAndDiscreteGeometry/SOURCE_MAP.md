# 凸几何与离散几何

第一批核对第一章练习 1.1 及其配对解答，教材修订为 `83557766cc91383beb8d514e1de88083b5494b33`。[教材](../../../../books/convex-and-discrete-geometry/01_convex_hulls_and_support.md) · [题解](../../../../books/convex-and-discrete-geometry/SOLUTIONS.md#第一章) · [来源锚](../../../source-anchors/book-convex-and-discrete-geometry/01-convex-hulls-and-support.md) · [来源索引](SOURCE_INDEX.jsonl)

[`RectangleHull.lean`](RectangleHull.lean) 按题设顺序在实坐标平面中定义四个顶点。`rectangle_hull` 证明它们的凸包恰为闭矩形 $[0,2]\times[0,1]$。`rectangle_weights_spec` 验证题解给出的四个权重，对闭矩形内任意点均非负、相加为 $1$，且加权和等于该点。凸包向矩形的包含使用矩形的凸性。

教材对象登记为 `proved`，配对解答登记为 `conclusions_matched`。从 `formalization/` 使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 可单独复核本批。

```sh
lake build +MathLibrary.Geometry.ConvexAndDiscreteGeometry.RectangleHull:olean
python3 verify_sources.py --index MathLibrary/Geometry/ConvexAndDiscreteGeometry/SOURCE_INDEX.jsonl
```

索引重放核对题面、题解的原文哈希和四个声明。模块的七个内核声明所依赖的公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。
