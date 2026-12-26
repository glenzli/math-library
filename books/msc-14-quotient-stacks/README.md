# 有限群作用的商栈

把一个点的轨道当作一个新点，会忘掉哪些群元素把原来的点固定下来。允许在覆盖上选坐标以后，还有另一层信息要记：各处选的坐标怎样对齐，以及这些选择能否在原底上同时作出。本书先用有限群的作用群胚与拓扑扭子说明这两层信息，再计算同时反号的仿射平面在域上的商栈对象。

先修包括群作用、拓扑上的覆盖和仿射概形与代数同态的对应。乘法群的线丛模型及一维根栈图可参看《层论与层上同调》。[线丛扭子](https://github.com/glenzli/math-library/blob/34c981199c5e2b1d61c77145bc79075a89a2524a/books/sheaf-theory/22_line_torsors_and_quotient_stack_points.md) · [根栈的局部商图](https://github.com/glenzli/math-library/blob/34c981199c5e2b1d61c77145bc79075a89a2524a/books/sheaf-theory/24_root_stacks_along_divisors_and_inertia.md)

## 正文

1. [把作用箭头与局部坐标一起留下](01_action_groupoids_and_torsors.md)计算作用群胚的同构和稳定子，从局部标架的转移函数构造扭子，并检验圆周二重覆盖的全局截面。
2. [二次扭子怎样填满不变二次锥](02_quadratic_torsors_and_sign_quotient.md)分类特征不等于二的域上的二次扭子，给出同时反号商栈的对象、箭头与不变坐标，逐点区分实坐标与在覆盖上取得的坐标。

[习题解答](SOLUTIONS.md)

## 后续阅读

本单元证明有限群的拓扑扭子计算和一个商栈的域值群胚分类。一般 fppf 下降、代数栈图册与更高维的有限商可从作用群胚的栈化继续学习。商栈也称商叠，本册属 MSC2020 14A20。[MSC2020 第 33 页](https://msc2020.org/MSC_2020.pdf#page=33) · [Stacks Project 第 95.15 节](https://stacks.math.columbia.edu/tag/04UV)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
