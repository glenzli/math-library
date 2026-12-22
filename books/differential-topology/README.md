# 微分拓扑

球面上的水平集何时是一条圆，两张曲面何时沿曲线相交，哪些参数化会隐藏自交？从这些例子出发，引入光滑映射的正规形、嵌入和横截；随后用 Sard 定理选取好参数，并用正则原像的带符号计数定义映射度。再把逐点法空间拼成法丛，证明紧欧氏子流形的管状邻域与最近点投影；从非退化临界点的局部平方和出发，考察子水平集怎样随高度变化。先修为多元微积分中的逆函数定理、隐函数定理、Taylor 公式，以及点集拓扑的基础。第四章使用 Lebesgue 零测集与 Fubini 定理。

当前版本为扩写中的阶段稿。

## 正文

1. [微分拓扑的对象与第一个例子](01_introduction_to_differential_topology.md)
2. [常秩映射、浸入与嵌入](02_rank_immersions_embeddings.md)
3. [横截相交与纤维积](03_transversality_and_fiber_products.md)
4. [Sard 定理与参数横截](04_sard_and_parametric_transversality.md)
5. [从原像计数到映射度](05_degree_of_smooth_maps.md)
6. [向量丛与法丛](06_vector_bundles_and_normal_bundles.md)
7. [管状邻域与最近点投影](07_tubular_neighborhoods_and_retractions.md)
8. [Morse 引理与临界点指数](08_morse_lemma_and_index.md)
9. [Morse 函数与子水平集](09_morse_functions_and_sublevels.md)

10. [跨过一个 Morse 临界点：把新增部分压成一张圆盘](10_crossing_a_morse_critical_point.md)
11. [Morse 不等式：哪些临界点为同调留下了痕迹](11_morse_inequalities_and_euler_characteristic.md)
12. [定向交数与不动点的符号](12_oriented_intersection_and_fixed_point_signs.md)
13. [零截面、局部指标与 Poincaré–Hopf 定理](13_zero_section_indices_and_poincare_hopf.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

第十、十一章在同伦意义下证明正指数临界点的胞腔附着，再用相对同调推出 Morse 不等式。保留正方向厚度的光滑柄附着，以及用带定向的横截原像定义交数，可沿此继续。

对照阅读：John M. Lee，[Introduction to Smooth Manifolds](https://link.springer.com/book/10.1007/978-1-4419-9982-5)，第 2 版，第 4–6 章（正规形、子流形和横截），附录 C 定理 C.34、C.40（逆函数与隐函数定理）。

对照阅读：John Milnor，[Topology from the Differentiable Viewpoint](https://press.princeton.edu/books/paperback/9780691048338/topology-from-the-differentiable-viewpoint)，第 3–5 节（Sard 定理、模 2 度、整数度）；MIT [Geometry of Manifolds: Parametric Transversality](https://math.mit.edu/classes/18.965/2014FA/class3.pdf)，第 1 节（用参数投影判别横截）。

对照阅读：Lee 同书 “Vector Bundles” 一章；Ana Cannas da Silva，[Lectures on Symplectic Geometry](https://link.springer.com/book/10.1007/978-3-540-45330-7)，§6.2 与该讲的管状邻域习题（一般法丛及欧氏特例）。

对照阅读：John Milnor，[Morse Theory](https://press.princeton.edu/books/paperback/9780691080086/morse-theory)，第 2–3 节（非退化临界点、Morse 引理与临界值之间的子水平集）。

第十二、十三章把定向计数推广到横截子流形、不动点与向量丛零截面，并由 Morse 指数和局部度得到闭定向流形的 Poincaré–Hopf 定理。
