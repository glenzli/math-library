# 有限广义四边形

在方格中固定一个格点，再选一行不经过它的格点。沿同一列走，恰好能到达该行中的一点。把行、列换成抽象的点线关联，这种唯一投影仍然可以定义，而且足以推导整张点线表的大小。四维有限域向量空间提供了一个比方格更丰富的例子，其中能否连线由交错双线性型决定。

本书选取 [MSC 2020 的 51E12](https://msc2020.org/MSC_2020.pdf#page=134) 中的有限广义四边形。先修为集合计数、图的基本概念、有限域上的向量子空间与商空间。《仿射与射影几何》第二十章可用来复习一维子空间作为射影点的坐标模型。

## 正文

1. [唯一投影怎样数出全部点和线](01_unique_projection_and_counting.md)。用不相交线之间的投影建立厚型结构的统一线长及点度，再用两次计数求阶为 $(s,t)$ 的广义四边形的点线数。
2. [在四维辛空间中选出允许的线](02_symplectic_quadrangles.md)。证明全迷向二维子空间在射影空间中给出广义四边形 $W(q)$，用正交补和商空间验证公理及阶，并在 $\mathbb F_2$ 上逐项计算。

两章各有五道练习及[详细解答](SOLUTIONS.md)。

## 参考与后续单元

- 有限广义四边形的关联公理及阶的约定采用 Thas 与 Van Maldeghem 的定义 1.1。第一章先写局部的投影要求，再从厚性推出统一的点线度数。[J. A. Thas and H. Van Maldeghem, *Lax Embeddings of Generalized Quadrangles in Finite Projective Spaces*, §1](https://cage.ugent.be/~hvm/artikels/96.pdf#page=1)
- Govaert 的导论在第 1.2 节列出计数公式，第 1.4 节给出主公理与辛广义四边形 $W(q)$。本书中的计数、正交补和辛模型所需证明均给出。[Eline Govaert, *Some Contributions to the (Geometric) Theory of Generalized Polygons*, Ghent University, 2001, pp. 5, 7–8](https://backoffice.biblio.ugent.be/download/522146/1874063#page=15)

后续单元将从关联图的直径与围长进入更一般的广义多边形，再比较由二次型和交错型得到的有限典型例子。

许可协议采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
