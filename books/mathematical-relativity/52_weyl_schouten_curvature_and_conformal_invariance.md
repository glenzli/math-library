# 第五十二章　共形缩放改变了 Ricci 曲率，Riemann 曲率中的哪部分却能够保持

第五十章求出了共形联络差对 Ricci 张量及标量曲率的影响，第五十一章利用这些公式得到标量二阶算子的共形协变。Ricci 张量只是完整 Riemann 曲率的一种缩并。在至少四维的时空中，还存在不能仅从 Ricci 恢复的曲率成分。我们本章从代数的迹分解定义 Schouten 张量和 Weyl 曲率，计算完整 Riemann 曲率在共形缩放下的变换，进而证明提升一个指标的 Weyl 张量保持不变。这样就能解释为什么一个具有非零 Ricci 曲率的共形平直时空，其 Weyl 张量仍为零。

## 52.1　曲率指标约定和对称张量的乘积

沿用第五十章的号型
$\mathsf R(X,Y)Z=\nabla_X\nabla_YZ-\nabla_Y\nabla_XZ-\nabla_{[X,Y]}Z$，
$\operatorname{Ric}(Y,Z)=\operatorname{tr}[X\mapsto\mathsf R(X,Y)Z]$。
本章定义四下指标曲率
$$
 R_{ijkl}=g\bigl(\mathsf R(e_i,e_j)e_l,e_k\bigr),\qquad
 \operatorname{Ric}_{jl}=g^{ik}R_{ijkl}.
 \tag{52.1}
$$
因此常截面曲率 $K$ 的曲率张量写成 $R_{ijkl}=K(g_{ik}g_{jl}-g_{il}g_{jk})$。在这一约定中，对称二张量 $P$ 和度量 $g$ 的 Kulkarni–Nomizu 乘积定义为
$$
 (g\mathbin{\wedge} P)_{ijkl}
 =g_{ik}P_{jl}+g_{jl}P_{ik}-g_{il}P_{jk}-g_{jk}P_{il}.
 \tag{52.2}
$$
它具有与曲率张量相同的代数对称性（两对反对称、交换两对对称和第一 Bianchi 恒等式，可从 (52.2) 逐项核对）。缩并第一、第三指标给
$$
 g^{ik}(g\mathbin{\wedge} P)_{ijkl}
       =(d-2)P_{jl}+(\operatorname{tr}_gP)g_{jl}.
 \tag{52.3}
$$

## 52.2　从 Ricci 解出 Schouten 张量与 Weyl 分量

在维数 $d\ge3$ 时，希望找到一个对称张量 $P$ 使 $g\mathbin{\wedge} P$ 的缩并恰为 $\operatorname{Ric}$。由 (52.3) 再取迹，得 $2(d-1)\operatorname{tr}_gP=\operatorname{Scal}_g$。因此唯一可能的 $P$ 是
$$
 P=\frac1{d-2}\left(
          \operatorname{Ric}-\frac{\operatorname{Scal}}{2(d-1)}g
          \right).
 \tag{52.4}
$$
称为 Schouten 张量。定义 Weyl 曲率
$$
 W_{ijkl}=R_{ijkl}-(g\mathbin{\wedge} P)_{ijkl}.
 \tag{52.5}
$$

**命题 52.1（曲率的迹分解）。** Weyl 张量有 Riemann 曲率的代数对称性，且 $g^{ik}W_{ijkl}=0$。在 $d\ge3$ 下，$R=W+g\mathbin{\wedge} P$ 是以 $W$ 缩并为零、$P$ 对称为条件的唯一分解。

**证明。** 乘积 (52.2) 具有曲率张量对称性，故两者相减仍具此性质。代 (52.4) 于 (52.3) 恰恢复 $\operatorname{Ric}$，故差的缩并零。反之，为使差的缩并零，(52.3) 必须等于 $\operatorname{Ric}$；先取迹决定 $P$ 的迹，再由 $d-2\ne0$ 唯一恢复 $P$ 为 (52.4)。证毕。

例如 $d$ 维常截面曲率 $K$ 的度量满足 $\operatorname{Ric}=(d-1)K g,\operatorname{Scal}=d(d-1)K$。代入 (52.4) 得 $P=(K/2)g$，$g\mathbin{\wedge} P$ 恰是完整曲率，故 $W=0$。反之，Weyl 为零只说明曲率由 Ricci 决定，不说明 Ricci 或标量曲率也为零。

## 52.3　完整曲率在共形变换下的公式

设 $\tilde g=e^{2u}g$、$u$ 光滑，沿用第五十章的差张量 $C^k{}_{ij}=\delta^k_i u_j+\delta^k_j u_i-g_{ij}u^k$。记对称二张量
$$
 Q=-\nabla^2u+du\otimes du-\tfrac12|du|_g^2g .
 \tag{52.6}
$$
注意 Lorentz 度量下的 $|du|_g^2$ 可以为负。

**定理 52.2（Schouten 与完整曲率的共形变换）。** 在 $d\ge3$ 下，
$$
 \tilde P=P+Q,\qquad
 \tilde R_{ijkl}=e^{2u}\left[R_{ijkl}+(g\mathbin{\wedge} Q)_{ijkl}\right].
 \tag{52.7}
$$

**证明。** 先由第五十章 (50.4) 的 Ricci 和标量曲率式代入 $\tilde P=(\widetilde{\operatorname{Ric}}-\widetilde{\operatorname{Scal}}\tilde g/[2(d-1)])/(d-2)$。标量曲率前面的 $e^{-2u}$ 与 $\tilde g=e^{2u}g$ 相消。对 Hessian 的迹 $\Box_gu$，两个项的贡献正好抵消；对 $|du|_g^2g$，Ricci 中的系数为 $-(d-2)$，标量曲率项减去带来的系数为 $(d-2)/2$，合起来再除以 $d-2$ 得 $-1/2$。剩余 Hessian 与梯度外积分别给 $-\nabla^2u$、$du\otimes du$，故 $\tilde P=P+Q$。

为得全曲率公式，从联络差直接展开：
$$
 \tilde{\mathsf R}^{\,k}{}_{lij}
 =\mathsf R^{\,k}{}_{lij}+\nabla_i C^k{}_{jl}-\nabla_j C^k{}_{il}
        +C^k{}_{ip}C^p{}_{jl}-C^k{}_{jp}C^p{}_{il}.
 \tag{52.8}
$$
这里 $\mathsf R(e_i,e_j)e_l$ 的第 $k$ 个分量是 $\mathsf R^k{}_{lij}$。将右侧差的上标用 $g$ 降到第一对后的第三位置，先看导数项，因 $\nabla g=0$ 及 Hessian 对称，其值为
$$
 g_{kj}u_{il}-g_{jl}u_{ik}-g_{ki}u_{jl}+g_{il}u_{jk}
              =-(g\mathbin{\wedge}\nabla^2u)_{ijkl}.
$$
再记 $q=g^{ij}u_i u_j$，乘法项逐项展开可写为
$$
 \begin{split}
 &g_{ik}(u_j u_l-qg_{jl})+g_{jl}u_i u_k\\
 &\quad-g_{jk}(u_i u_l-qg_{il})-g_{il}u_j u_k
 =\bigl[g\mathbin{\wedge}(du\otimes du-\tfrac12 qg)\bigr]_{ijkl}.
 \end{split}
$$
合起来为 $g\mathbin{\wedge} Q$。最后，$\tilde R_{ijkl}$ 使用的是 $\tilde g$ 降指标，不是 $g$，所以全式还要乘 $e^{2u}$，即第二式。证毕。

## 52.4　Weyl 张量的共形不变形式

**定理 52.3（Weyl 共形协变）。** 维数 $d\ge3$，在上述约定下
$$
 \tilde W_{ijkl}=e^{2u}W_{ijkl},\qquad
 \tilde W^k{}_{lij}=W^k{}_{lij}.
 \tag{52.9}
$$
更高维时该张量可以非零。特别地，若 $g$ 在局部是平直度量的共形倍数，则 $W$ 在该局部域为零。

**证明。** 由 (52.7)、(52.5)，
$\tilde W=\tilde R-\tilde g\mathbin{\wedge}\tilde P=e^{2u}(R+g\mathbin{\wedge} Q)-e^{2u}g\mathbin{\wedge}(P+Q)=e^{2u}W$。
再用 $\tilde g^{-1}=e^{-2u}g^{-1}$ 升第三指标得第二式。平直度量有零 Riemann 和零 Weyl，故它的共形缩放依然零 Weyl。证毕。

该结论证明的是共形平直必然蕴含 Weyl 为零的方向；没有在本章证明其逆向的局部共形坐标构造。在三维情形 Weyl 张量本身没有独立曲率自由度，判断共形平直需要其他微分条件，因此尤其不能仅从这里的变换式宣称逆向结论。

**例题 52.4（平直空间切片的 FLRW）。** 设四维 $g_0=-d\eta^2+\sum_i(dx^i)^2$，$\tilde g=a(\eta)^2g_0$，$a>0$。因 $g_0$ 平直，$\tilde W=0$，而第五十章已给 $\widetilde{\operatorname{Scal}}=6a''/a^3$，一般不零。这说明均匀各向同性模型中消失的是 Weyl 曲率，而不是整个时空曲率。

**例题 52.5（Einstein 度量不必 Weyl 为零）。** 取一个二维 Lorentz 常截面曲率 $K_1$ 的空间和一个二维 Riemann 常截面曲率 $K_2$ 的空间的度量直积 $g=g_1\oplus g_2$。直积联络分解，故两个子空间的混合曲率为零，$\operatorname{Ric}=K_1g_1+K_2g_2$，$\operatorname{Scal}=2(K_1+K_2)$。在四维由 (52.4) 得
$P=(2K_1-K_2)g_1/6+(2K_2-K_1)g_2/6$。
对两个因子各取一条度量平方非零的切向量 $X,Y$（即 $g_1(X,X)\ne0,g_2(Y,Y)\ne0$），混合 Weyl 分量
$$
 W(X,Y,X,Y)=-\frac{K_1+K_2}{6}\,g_1(X,X)g_2(Y,Y).
$$
这是因为混合 Riemann 分量为零而 $g\mathbin{\wedge} P$ 对该分量为上式的相反数。若 $K_1=K_2\ne0$，整个度量满足 $\operatorname{Ric}=K_1 g$，却具有非零 Weyl，因而 Einstein 条件不够使完整曲率为常截面曲率。

## 习题

<div data-mb-exercise="ch52-ex01">

**练习 52.1。** 从 (52.2) 逐项作 $g^{ik}$ 缩并，推导 (52.3)，再求迹说明 (52.4) 的系数为何唯一。

</div>

<div data-mb-exercise="ch52-ex02">

**练习 52.2。** 对四维 Einstein 度量 $\operatorname{Ric}=\Lambda g$，求 $P$，并用曲率分解说明在 $W=0$ 的附加条件下，其截面曲率必为 $\Lambda/3$。

</div>

<div data-mb-exercise="ch52-ex03">

**练习 52.3。** 在四维情形，取共形因子 $u$ 为常数，说明四下指标的 Weyl 张量、提升一指标的 Weyl 张量以及 Weyl 全缩并平方 $W_{ijkl}W^{ijkl}$ 分别如何变换。

</div>

<div data-mb-exercise="ch52-ex04">

**练习 52.4。** 对例题52.4 的 $u=\log a(\eta)$，在平直坐标中直接计算 $Q_{00}$、空间 $Q_{ij}$，验证 $\tilde P=Q$。这里指标 $0$ 对应 $\eta$。

</div>

<div data-mb-exercise="ch52-ex05">

**练习 52.5。** 在例题52.5 中令 $K_2=-K_1$，证明此时混合 Weyl 分量与各因子内部的 Weyl 分量都为零，但若 $K_1\ne0$，Ricci 仍不为零。

</div>
