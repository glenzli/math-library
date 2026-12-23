# 第十七章　同一张方差分析表里，为什么要除以两个误差均方

上一章的瓷片记录排成一张完整的温度和涂层组合表。若把全部剩余平方和平均成一个误差项，表面上自由度更多，温度检验却未必更可靠：炉内片差只告诉我们涂层对比通常有多抖，不能代表不同炉之间的共同漂移。本章直接把数据投影到炉平均和炉内对比两个空间，找出每个检验的分子、分母和自由度，并说明这套精确结论依赖哪些模型条件。

## 17.1 炉平均与炉内差各有一个方差尺度

沿用[第十六章](16_split_plot_randomization_and_contrasts.md)，假定 $r,a,b\ge2$，两层误差现在都取高斯，容许 $\sigma_W^2=0$ 但要求 $\sigma_S^2>0$。令
$$
M_d=\frac{\mathbf1_d\mathbf1_d^\top}{d},\qquad C_d=I_d-M_d.
$$
$M_d$ 沿常数方向取平均，$C_d$ 取零和对比。把所有观测视为 $\mathbb R^r\otimes\mathbb R^a\otimes\mathbb R^b$ 的向量 $Y$，从左至右对应区组、炉因素与片因素。

一炉内误差协方差为 $\sigma_S^2 I_b+\sigma_W^2\mathbf1_b\mathbf1_b^\top$。因此炉平均的**单位范数方向** $\mathbf1_b/\sqrt b$ 上，方差尺度是 $\lambda_W=\sigma_S^2+b\sigma_W^2$；炉内零和空间的方差是 $\lambda_S=\sigma_S^2$。不要把第一项写成炉平均原单位的方差 $\sigma_W^2+\sigma_S^2/b$：平方和使用的是向量投影，常数方向的坐标实际为 $\sqrt b\,\bar Y_{ij\cdot}$。整个误差协方差便是
$$
\lambda_W(I_r\otimes I_a\otimes M_b)+\lambda_S(I_r\otimes I_a\otimes C_b).
$$

## 17.2 选分子之前，先给它找对照尺度

对任一投影 $P$ 定义 $SS(P)=\|PY\|^2$，自由度 $\nu(P)=\operatorname{rank}P$，均方 $MS(P)=SS(P)/\nu(P)$。除总均值和区组自身外，需要以下五行：

| 成分 | 投影 | 自由度 | 用于零假设检验时的方差尺度 |
| --- | --- | ---: | --- |
| 温度 $A$ | $M_r\otimes C_a\otimes M_b$ | $a-1$ | $\lambda_W$ |
| 整炉误差 $E_W$ | $C_r\otimes C_a\otimes M_b$ | $(r-1)(a-1)$ | $\lambda_W$ |
| 涂层 $B$ | $M_r\otimes M_a\otimes C_b$ | $b-1$ | $\lambda_S$ |
| $A\times B$ | $M_r\otimes C_a\otimes C_b$ | $(a-1)(b-1)$ | $\lambda_S$ |
| 单片层误差 $E_S$ | $C_r\otimes I_a\otimes C_b$ | $a(r-1)(b-1)$ | $\lambda_S$ |

整炉误差是把每炉平均减去相应区组和温度均值后留下的变化。单片层误差是先在每炉内中心化，再减去该温度下同一涂层对比的跨区组平均。写回平均数的形式，
$$
\begin{aligned}
SS(E_W)&=b\sum_{i,j}\bigl(\bar Y_{ij\cdot}-\bar Y_{i\cdot\cdot}-\bar Y_{\cdot j\cdot}+\bar Y_{\cdot\cdot\cdot}\bigr)^2,\\
SS(E_S)&=\sum_{i,j,k}\bigl(Y_{ijk}-\bar Y_{ij\cdot}-\bar Y_{\cdot jk}+\bar Y_{\cdot j\cdot}\bigr)^2.
\end{aligned}
$$
第二行把区组之间的炉内对比波动合到一起。这要求模型中没有额外的固定区组与涂层交互。若某天会同时系统改变某个涂层的表现，就应重新为相应层次建模，不能把它直接塞进这张表。

**定理 17.1（分层的精确 $F$ 比）。** 对应固定效应为零时，
$$
\frac{MS(A)}{MS(E_W)}\sim F_{a-1,(r-1)(a-1)},\qquad
\frac{MS(B)}{MS(E_S)}\sim F_{b-1,a(r-1)(b-1)},\qquad
\frac{MS(A\times B)}{MS(E_S)}\sim F_{(a-1)(b-1),a(r-1)(b-1)}.
$$

**证明。** 表中五个投影相互正交；在各自投影的像空间内，误差协方差恰为同一个标量乘单位阵。选取每个像空间的正交基，高斯噪声的这些坐标于是互相独立。两种残差投影都将固定均值向量消去；三个分子投影分别只留下要检验的固定效应。对应原假设成立时，该分子的均值也消失。每个平方和除以所在的方差尺度，就是以投影秩为自由度的卡方变量。匹配同一尺度，两独立卡方各除自由度之比即给出所列 $F$ 分布。$\square$

独立的是上述五个平方和；两个片层的 $F$ 比共享误差均方，所以不能因它们各自服从 $F$ 就将两者视为独立。另可从误差均方的期望推出方差分量的矩估计：
$$
\widehat{\sigma_S^2}=MS(E_S),\qquad
\widehat{\sigma_W^2}=\frac{MS(E_W)-MS(E_S)}{b}.
$$
第二式无偏但可能为负，不宜把负值理解成负的物理波动；若要求非负，需要新的估计约束。直接截零也会改变估计的偏差。

## 习题

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 设 $r=4,a=3,b=2$，求表中五行各自的自由度。把总均值和区组效应算上，检查维数相加是否等于观测数。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 设 $r=3,a=b=2$，温度码 $x_j$、涂层码 $z_k$ 都各取 $\pm1$。观测为 $Y_{ijk}=10+x_j h_i+z_k m_i+x_jz_k n_i$，其中 $h=(1,2,3),m=(0,0,3),n=(1,2,3)$。求三个检验的平方和、两个误差平方和以及三个 $F$ 值。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 设 $b=2$，观察到 $MS(E_W)=14$、$MS(E_S)=6$，求两个方差分量的矩估计。如果两个数调换，矩估计的负号意味着什么？

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 在温度零效应下，误以为该用 $MS(A)/MS(E_S)$。给出这个比值的真实分布；若 $\sigma_W^2>0$，仍按未缩放的相应 $F$ 临界值拒绝，会偏保守还是偏激进？

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 设 $r=3,a=2,b=3$，且涂层与交互的两个零假设同时成立。写出两个片层 $F$ 比的公共随机分母，计算它们的协方差，并说明它们为何不同于分属两层的检验比。

</div>

[查看本章题解](SOLUTIONS.md#第十七章)
