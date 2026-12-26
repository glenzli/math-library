# 有向直线的微分几何

空间中的一条有向直线可以用一支单位箭头和一个点记下。点可沿线滑动，唯一不必再选的是离原点最近的垂足。当箭头转动时，垂足可以和方向的变化作内积，这就给出了直线空间上的一形式。本书用它找出哪些两参数直线族来自曲面的法线，并计算沿同一批法线可以恢复哪些不同曲面。

本书选取 [MSC 2020 的 53A25 微分线几何](https://msc2020.org/MSC_2020.pdf#page=139)。先修为向量内积、流形的切空间和余切空间，以及一形式、外微分和拉回。《仿射与射影几何》第十六章介绍射影直线的 Plücker 坐标，本书使用欧氏垂足和单位方向。

## 正文

1. [用垂足和方向给直线编号](01_oriented_lines_and_cotangent_bundle.md)。把有向直线空间识别为球面的余切丛，推导典范一形式与辛形式，核对刚体变换。
2. [沿同一批法线恢复曲面](02_normal_congruences_and_reconstruction.md)。证明曲面法线族的拉格朗日条件，局部求原函数并检查恢复曲面的秩，在球面、平面和柱面上计算。

两章各有五道练习及[详细解答](SOLUTIONS.md)。

## 参考与后续单元

- Guilfoyle 与 Klingenberg 的 §3 用单位方向和到原点的垂距向量识别有向线空间与 $TS^2$，§6 的命题 10 讨论法线族与拉格朗日条件。其 §2 的坐标约定取 $\Omega=d\Theta$，本书把辛形式定义为 $\omega=-d\theta$，两者的消失条件相同。本书用实向量直接推导恢复公式和正则性判定。[Brendan Guilfoyle and Wilhelm Klingenberg, *An Indefinite Kähler Metric on the Space of Oriented Lines*, arXiv:math/0407490v1, 2004](https://arxiv.org/pdf/math/0407490v1)

后续可研究平行法面在哪些距离失去浸入性，以及一形式的闭路积分如何限制整族直线的全局法面。

许可协议采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
