# 射影平面曲线

从一条平面曲线上取相邻的点，用齐次坐标记录它们的位置。每个点的坐标都可以乘上一个非零数，因此直接对坐标求导时，结果依赖所选的代表。把位置、一阶导数和二阶导数组成的行列式调为一，就能消除这种自由度。由此读出的三阶微分方程，还能用来判断一段曲线是否落在二次曲线上。

本书选取 [MSC 2020 的 53A20 射影微分几何](https://msc2020.org/MSC_2020.pdf#page=139) 中的实射影平面曲线。先修为线性代数、行列式、链式法则和实射影平面的齐次坐标。《仿射与射影几何》第二章和第七章分别提供射影点、仿射图及二次曲线参数化的背景。本书从这些对象进入曲线沿参数的微分计算。

## 正文

1. [选定同一个齐次代表](01_normalized_projective_lift.md)。用行列式规范曲线的提升，导出没有二阶项的三阶方程，并比较抛物线与指数图像。
2. [用三次微分识别二次曲线](02_cubic_differential_and_conics.md)。追踪系数随参数的变化，用二阶方程解的乘积证明二次曲线的局部判别，并比较整段消失与单点消失。

两章各有五道练习及配对的[详细解答](SOLUTIONS.md)。

## 参考与后续单元

- Hildebrand 第 1 节、式 (2) 与式 (3) 使用 $\det(y'',y',y)=1$ 的列序。本文取 $\det(y,y',y'')=1$，两个规范提升相差常因子 $-1$，其方程系数相同。在本文的符号下，文中的 $\alpha=p/2$、$\beta=q-p'/2$。规范化、换参公式、线性初值问题和二次曲线判别所需的推导均在书内给出。[Roland Hildebrand, *Natural parameterizations of closed projective plane curves*, arXiv:1810.06675v2, 2020, §1](https://arxiv.org/pdf/1810.06675v2#page=1)
- 射影微分几何中的局部标架、三次形式和射影弧长可进一步对读 Ovsienko 与 Tabachnikov 的专著第一章。后续单元可在三次微分无零点的弧上引入射影弧长，再研究该参数下的剩余系数如何区分曲线。闭曲线的全局参数及穿过零点的延拓需要另行分析。[Valentin Ovsienko and Serge Tabachnikov, *Projective Differential Geometry Old and New*, Cambridge University Press, 2005](https://www.cambridge.org/core/books/projective-differential-geometry-old-and-new/25BE15C0126E8A1D8F5EC90827C7704B)

许可协议采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
