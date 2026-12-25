# 第一百二十一章　Griffiths 正性与行列式扭转

Nakano 正性能够直接控制带向量丛形式的曲率项，但在某些几何问题里，更容易知道的只是 Griffiths 正性：沿一个底空间方向固定一个纤维向量测试曲率。两种正性条件之间的差距可以用一个有限维曲率矩阵明确展示；另一方面，给向量丛张量上它的行列式线丛之后，曲率会多出一个迹项，而这个迹项恰好能通过复 Gaussian 平均补偿可分解张量测试的不足。下面给出这一转换的完整线性代数证明，并把它接到上一章的消失定理。

## 121.1　Griffiths 正而非 Nakano 正的曲率

取底空间与纤维维数均为 $2$，给定单位基。记 $E_{ij}$ 为矩阵单位（第 $i$ 行、第 $j$ 列为 $1$），$a>1$，定义
$$
                   R_{i\bar j}=\delta_{ij}I_2+aE_{ij}.
\tag{121.1}
$$
它满足 $R_{i\bar j}^*=R_{j\bar i}$，所以是允许的 Hermitian 曲率张量型。对可分解张量 $u_i=v_iw$，其中 $v=(v_1,v_2)$、$w=(w_1,w_2)$，按 (120.1) 计算：
$$
 Q(v\otimes w)=\|v\|^2\|w\|^2+
                          a\left|\sum_i v_i\bar w_i\right|^2>0
$$
当 $v,w$ 均非零时成立。因此 (121.1) 具有 Griffiths 正性。

而对一般张量，写 $u_i=(u_{i,1},u_{i,2})$，有
$$
               Q(u)=\sum_{i,j}|u_{i,j}|^2+
                            a\sum_{i,j}u_{i,j}\bar u_{j,i}.
$$
取反对称非零张量 $u_{1,2}=1$、$u_{2,1}=-1$、$u_{1,1}=u_{2,2}=0$，得到 $Q(u)=2-2a<0$。所以它不是 Nakano 半正。

这种点态张量可以实现为局部全纯丛的 Chern 曲率。具体地，在 $\mathbb C^2$ 原点附近的平凡秩二丛上，选 Hermitian 度量矩阵
$$
                    H(z)=I_2-\sum_{i,j}R_{i\bar j}z_i\bar z_j .
$$
该矩阵 Hermitian 且在充分小邻域内严格正，因为在原点为 $I_2$。原点处一阶导数为零，依据第六十一章 $A=H^{-1}\partial H$、$\Theta=\bar\partial A$ 的公式，曲率系数恰为 $-\partial_i\partial_{\bar j}H(0)=R_{i\bar j}$（将 $d\bar z_j\wedge dz_i$ 转为 $-dz_i\wedge d\bar z_j$）。Griffiths 正性在充分小邻域内仍保持：单位可分解张量方向组成紧集，原点的严格正下界在连续扰动下仍为正；而原点的反对称张量已经否定 Nakano 半正性。由此不是仅一个纯形式矩阵反例，而是具有实际局部 Hermitian 正性差异的模型。

## 121.2　复 Gaussian 的四阶矩

令 $w=(w_1,\ldots,w_r)\in\mathbb C^r$ 按概率密度 $\pi^{-r}e^{-\|w\|^2}dV(w)$ 分布。各坐标独立且相位均匀分布，单个坐标的径向积分给 $\mathbb E|w_j|^2=1$ 和 $\mathbb E|w_j|^4=2$：因为 $|w_j|^2$ 的密度是 $e^{-t}$（$t\ge0$），对 $t$ 或 $t^2$ 积分得 $1$ 或 $2$。因相位正交、坐标独立，四阶混合矩为
$$
              \mathbb E(\bar w_\alpha w_\beta
                                w_\gamma\bar w_\delta)
                          =\delta_{\alpha\beta}\delta_{\gamma\delta}
                             +\delta_{\alpha\gamma}\delta_{\beta\delta}.
\tag{121.2}
$$
确实，只有反全纯指标的多重集 $\{\alpha,\delta\}$ 等于全纯指标的多重集 $\{\beta,\gamma\}$ 时相位平均才非零；当四个指标全相同，两种匹配同时成立而给值 $2$；当两个不同指标恰匹配时独立二阶矩给 $1$，这就是右侧的全部情况。

固定任意向量 $u_i\in\mathbb C^r$，令 $v_i(w)=\langle u_i,w\rangle$（对第一变量线性）。对于任意 Hermitian 曲率张量 $R_{i\bar j}$，使用 (121.2) 按纤维指标展开，得到恒等式
$$
 \begin{aligned}
  &\mathbb E\!\left[\sum_{i,j} v_i(w)\overline{v_j(w)}
                                      \langle R_{i\bar j}w,w\rangle\right]\\
  &\quad=\sum_{i,j}\langle R_{i\bar j}u_i,u_j\rangle+
               \sum_{i,j}(\operatorname{tr}R_{i\bar j})\langle u_i,u_j\rangle .
 \end{aligned}
\tag{121.3}
$$
为看清两个项的来源，对固定的 $i,j$ 写成
$$
  \sum_{\alpha,\beta,\gamma,\delta}
       (u_i)_\alpha\overline{(u_j)_\beta}(R_{i\bar j})_{\delta\gamma}
                    \mathbb E(\bar w_\alpha w_\beta
                                          w_\gamma\bar w_\delta).
$$
第一种指标匹配使 $\alpha=\beta$、$\gamma=\delta$，产生迹乘内积；第二种使 $\alpha=\gamma$、$\beta=\delta$，产生 $R_{i\bar j}$ 作用于 $u_i$ 后与 $u_j$ 的配对。这说明行列式曲率的迹项并非随意加入，而是恰好出现于可分解张量的四阶矩平均。

## 121.3　Demailly–Skoda 扭转定理

**定理 121.1。** 若 Hermitian 全纯向量丛 $E$ Griffiths 正（或半正），则赋以诱导张量度量的 $E\otimes\det E$ Nakano 正（或半正）。

**证明。** 固定任意一点并选底空间及纤维的单位基，令 $R_{i\bar j}$ 是该点的曲率矩阵。行列式线丛的曲率为 $\operatorname{tr}R_{i\bar j}$，张量积曲率因此为
$$
                R'_{i\bar j}=R_{i\bar j}
                                       +(\operatorname{tr}R_{i\bar j})I_E .
$$
这也可直接用第六十一章的诱导 Chern 联络乘积法则得到。利用单位行列式框架可以将 $E\otimes\det E$ 的任意张量写成纤维向量列 $u_i$，其 Nakano 二次型恰为 (121.3) 的右侧。

若 $R$ Griffiths 半正，(121.3) 左侧的每个被平均的值都是曲率在可分解张量 $v(w)\otimes w$ 上的测试，故非负，所以扭转后二次型非负。若严格正，则在这一点的紧单位底方向与单位纤维方向上有一致正常数 $\eta>0$，使
$$
       \sum_{i,j}v_i\bar v_j\langle R_{i\bar j}w,w\rangle
                               \ge\eta\|v\|^2\|w\|^2.
$$
代 $v_i=\langle u_i,w\rangle$，取 Gaussian 平均。由 (121.2)，或在酉基中将每个 $u_i$ 转到一个坐标方向后直接算二阶和四阶矩，
$$
          \mathbb E\big(|\langle u_i,w\rangle|^2\|w\|^2\big)
                                    =(r+1)\|u_i\|^2.
$$
于是扭转后的 Nakano 二次型至少为 $\eta(r+1)\sum_i\|u_i\|^2$，对非零张量严格正。证毕。

如果 $X$ 紧 Kähler 且 $E$ Griffiths 正，则由上一章的 Nakano 消失定理，直接得到
$$
                    H^q(X,K_X\otimes E\otimes\det E)=0
                                  \qquad(q>0).
\tag{121.4}
$$
这是 Griffiths 正性经过明确的行列式扭转后获得的曲率消失结论。它不需要假设原丛已经 Nakano 正，亦不宣称去掉扭转就一定成立。

## 习题

<div data-mb-exercise="ch121-ex01">

**练习 121.1。** 对 (121.1) 直接计算 Griffiths 二次型，及在反对称张量上 Nakano 二次型的值。若 $a=1$，这个张量是否仍给 Nakano 负方向？

</div>

<div data-mb-exercise="ch121-ex02">

**练习 121.2。** 设 $n=r=2$，仍取 (121.1) 的曲率，直接计算 $\operatorname{tr}R_{i\bar j}$，并证明行列式扭转后的曲率为 Nakano 正，不使用 Gaussian 证明。

</div>

<div data-mb-exercise="ch121-ex03">

**练习 121.3。** 独立按一维 Gaussian 径向积分验证 $\mathbb E|w_1|^2=1$、$\mathbb E|w_1|^4=2$，以及 $i\ne j$ 时的 $\mathbb E(|w_i|^2|w_j|^2)=1$。

</div>

<div data-mb-exercise="ch121-ex04">

**练习 121.4。** 对任意非零纤维向量 $u$，用酉不变性和上一题，计算 $\mathbb E(|\langle u,w\rangle|^2\|w\|^2)$。说明这一计算为何在定理 121.1 中给出严格正性。

</div>

<div data-mb-exercise="ch121-ex05">

**练习 121.5。** 若 $L$ 是秩一的严格正线丛，说明定理 121.1 在此情形的扭转是什么，并由其推导相应的 Kodaira 型消失。解释该结论为何比原来的线丛正性结论使用了额外张量因子。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十一章)
