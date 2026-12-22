# 三维流形拓扑

本书从具体例子进入三维流形拓扑，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [三球面如何由两个实心环面粘成](01_introduction_to_three_manifold_topology.md)
2. [两块实心环面的粘合与透镜空间](02_genus_one_gluings_and_lens_spaces.md)
3. [Dehn 填充与结外部的子午线、经线](03_dehn_filling_and_knot_exteriors.md)

4. [Heegaard 图的交叉矩阵与整系数同调](04_heegaard_diagrams_and_intersection_matrices.md)
5. [映射环面与沿圆周绕回的单值变换](05_mapping_tori_and_surface_monodromy.md)

6. [曲面上的主圆丛与拼接 Euler 数](06_circle_bundles_and_clutching_euler_number.md)
7. [Seifert 纤维化与例外纤维的同调](07_seifert_fibers_and_homology.md)
8. [挠同调群还缺什么：模整数的链环配对](08_torsion_linking_pairings_and_duality.md)
9. [从四维的整数交矩阵读出边界的分数链环](09_boundary_linking_and_intersection_matrices.md)

10. [沿球面切开：连通和与回绕的一圈](10_sphere_cuts_and_connected_sums.md)
11. [沿环面粘接：哪些回路没有被杀掉](11_incompressible_torus_gluings.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

第一章显式拆开三球面；第二章改换接缝斜率，算出透镜空间的基本群、同调及对角旋转商的边界坐标；第三章把一个实心环面填到给定外部空间上，区分子午线、首选经线与同调读数。第二、三章使用基本群、van Kampen 定理及 Mayer–Vietoris 正合列，可与《代数拓扑与同伦论》并读。第四章从更高属 Heegaard 分割面的两套子午线得到同调交叉矩阵；第五章把曲面沿圆周的单值变换写成映射环面的群关系与同调正合列。第六章把曲面主圆丛的过渡函数化为一个有符号的整数；第七章从 Seifert 实心环面模型的填盘斜率求整系数同调。第十章比较分离和不分离的球面切开，第十一章证明环面接缝的基本群何时嵌入。一般的素分解与典范环面分解留给后续。

## 参考文献

第八、九章从三维挠链环出发，证明其非奇异性，再从四维围填的交矩阵读出边界的分数配对。

- Allen Hatcher，[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html)，第 1、2 章。查基本群的粘合定理、同调正合列及透镜空间的同调背景。
- Danny Calegari，[3-Manifolds, Chapter 0: Constructions and Examples](https://math.uchicago.edu/~dannyc/books/3manifolds/3_manifolds_chapter_0.pdf)，§1–2。可并读透镜空间、结外部及 Dehn 填充；本书用明确的子午线第一列来消除记号方向的歧义。
- Charles D. Frohman、Joanna Kania-Bartoszynska，[Dubois torsion, A-polynomial and quantum invariants](https://ems.press/content/serial-article-files/36776?nt=1#page=6)，*Quantum Topology* 4 (2013)，§2.2，第 192 页。练习 3.5 的三叶结群及边界词取自此处，填充关系与置换计算在题解中给出。

- Danny Calegari，[3-Manifolds, Chapter 0](https://math.uchicago.edu/~dannyc/books/3manifolds/3_manifolds_chapter_0.pdf#page=6)，§1.3，查 Heegaard 分解、横盘图和由附着曲线读出的群表示。
- Allen Hatcher，[Algebraic Topology, Chapter 2](https://pi.math.cornell.edu/~hatcher/AT/ATchapters.html)，例 2.48，比较映射环面的同调正合列；[Notes on Basic 3-Manifold Topology, §2.2](https://pi.math.cornell.edu/~hatcher/3M/3Mfds.pdf#page=47) 讨论环面丛和更细的分类。
- Allen Hatcher，[Vector Bundles and K-Theory, §1.2](https://pi.math.cornell.edu/~Hatcher/VBKT/VB.pdf#page=24)，定理 1.6；[Notes on Basic 3-Manifold Topology, §2.1](https://pi.math.cornell.edu/~hatcher/3M/3Mfds.pdf#page=33)，查 Seifert 实心环面的模型和纤维化分类。第六、七章使用自己的有向圈与斜率约定。
